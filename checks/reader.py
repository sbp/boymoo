"""A reader of the text of spec/formats.md, for tests, and its canonical text.

Usage, from the root of the repository:

    python3 checks/reader.py [-c] [-p FILE]... FILE...

It reads each FILE as a text of ACL2 Core and writes the canonical text of
each, one after another, to standard output. The package and hidden-package
records of spec/ground.txt, of each file named by -p, in order, and of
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
                                 startup package names. Raises
                                 ReadError(FORM, MESSAGE).
    semantic(form, packages=None) the statement or program record carried by
                                 FORM, in the argument order used by its
                                 consumers. Other forms pass through.
    ground_records(forms)        the package, definition, primitive and
                                 clause records of the initialization source.
    packages_of(*datas)          the table of packages of the texts DATAS.
    write(datum, bare=None)      the canonical text of a datum; with BARE,
                                 a test from bare_test, each symbol that
                                 passes it is written by its name alone.
    canonical(forms, bare=None)  the canonical text of a list of forms; with
                                 BARE, as write.
    bare_test(packages, current=b"ACL2")
                                 the test whether a symbol is written bare in
                                 the current package CURRENT.
    IN_ACL2                      the text (in-package "ACL2") and a line
                                 feed, the head of each proofs document that
                                 is written with bare_test(packages).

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
CL, ACL2, KEYWORD = b"COMMON-LISP", b"ACL2", b"KEYWORD"
STARTUP_PACKAGES = (CL, ACL2, KEYWORD, b"ACL2-INPUT-CHANNEL", b"ACL2-OUTPUT-CHANNEL")
EVENT_HOME = dict.fromkeys((b"defun", b"defmacro", b"in-package"), CL)
EVENT_HOME.update(dict.fromkeys((
    b"defpkg", b"defconst", b"defund", b"defthm", b"defaxiom", b"defchoose", b"defstobj",
    b"encapsulate", b"mutual-recursion", b"defattach", b"table", b"local",
    b"in-theory", b"set-bogus-mutual-recursion-ok", b"set-ignore-ok",
    b"set-irrelevant-formals-ok", b"verify-termination",
), ACL2))
NIL = ("sym", CL, b"NIL")
T = ("sym", CL, b"T")
SPACES = re.compile(rb"(?:[ \n]|;[ -~]*)*")  # whitespace, but for a bad byte
RUN = re.compile(rb"[A-Z0-9\-+*/<=>!?$%&_^~.@]*")
INSIDE = {34: re.compile(rb'[^"\\]*'), 124: re.compile(rb"[^|\\]*")}
FINAL_DIGITS = re.compile(rb"[0-9]*$")
# Common Lisp specials in the ground theory with a decimal suffix.
SUFFIXED_CL_SPECIALS = frozenset((
    b"BOOLE-1", b"BOOLE-2", b"BOOLE-ANDC1", b"BOOLE-ANDC2", b"BOOLE-C1",
    b"BOOLE-C2", b"BOOLE-ORC1", b"BOOLE-ORC2", b"PRIN1",
))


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


def symbol(package, name):
    return ("sym", package, name)


def symbolp(value):
    return isinstance(value, tuple) and value[0] == "sym"


def keyword(name):
    return symbol(KEYWORD, name)


QUOTE = symbol(CL, b"QUOTE")
CONS = symbol(CL, b"CONS")
LAMBDA = symbol(CL, b"LAMBDA")
LET = symbol(CL, b"LET")
DECLARE = symbol(CL, b"DECLARE")
IGNORE = symbol(CL, b"IGNORE")
IGNORABLE = symbol(CL, b"IGNORABLE")
MV = symbol(ACL2, b"MV")
MV_LET = symbol(ACL2, b"MV-LET")
MV_LIST = symbol(ACL2, b"MV-LIST")
MV_LIST_DATA = symbol(ACL2, b"BOYMOO-MV-LIST-DATA")
MV_NTH = symbol(ACL2, b"MV-NTH")
STATE = symbol(ACL2, b"STATE")
HIDE = symbol(ACL2, b"HIDE")
SYNP = symbol(ACL2, b"SYNP")
SYNP_DATA = symbol(ACL2, b"BOYMOO-SYNP-DATA")


def imports_of(packages, package):
    return packages[package][1] if package in packages else {}


def unquote(value):
    if isinstance(value, list) and len(value) == 2 and value[0] == QUOTE:
        return value[1]
    return None


def term_variables(term):
    """ACL2's ALL-VARS order for a translated term."""
    pending = [term]
    variables = {}
    while pending:
        datum = pending.pop()
        if symbolp(datum):
            variables.setdefault(datum, None)
        elif isinstance(datum, list) and datum and datum[0] != QUOTE:
            pending.extend(reversed(datum[1:]))
    return list(reversed(variables))


def logical_mv_let(arguments):
    formals, value, *declarations, body = arguments
    if not isinstance(formals, list) or len(formals) < 2 or not all(map(symbolp, formals)):
        return None
    ignored = set()
    if declarations:
        declaration = declarations[0]
        if not isinstance(declaration, list) or not declaration or declaration[0] != DECLARE:
            return None
        for clause in declaration[1:]:
            if (not isinstance(clause, list) or not clause or clause[0] not in (IGNORE, IGNORABLE)
                    or any(var not in formals for var in clause[1:])):
                return None
            if clause[0] == IGNORE:
                ignored.update(clause[1:])
    source, result = logical_term(value), logical_term(body)
    extras = [var for var in term_variables(result) if var not in formals]
    avoid = set(extras + term_variables(source))
    temporary = MV
    suffix = 0
    while temporary in avoid:
        temporary = symbol(ACL2, b"MV%d" % suffix)
        suffix += 1
    projections = []
    for i, formal in enumerate(formals):
        nth = [MV_NTH, [QUOTE, i], temporary]
        projections.append([HIDE, nth] if formal in ignored else nth)
    inner = [[LAMBDA, formals + extras, result], *projections, *extras]
    return [[LAMBDA, [temporary, *extras], inner], source, *extras]


def logical_term(term):
    """Recover the translated term from native result forms and SYNP data."""
    if not isinstance(term, list) or not term or term[0] == QUOTE:
        return term
    head, *arguments = term
    if head == LAMBDA and len(arguments) == 2:
        formals, body = arguments
        return [head, formals, logical_term(body)]
    if head == [LAMBDA, [MV_LIST_DATA], MV_LIST_DATA] and len(arguments) == 1:
        wrapped = arguments[0]
        if isinstance(wrapped, list) and len(wrapped) == 3 and wrapped[0] == MV_LIST:
            count = unquote(wrapped[1])
            if isinstance(count, int) and count >= 2:
                return logical_term(wrapped[2])
    if head == MV and len(arguments) >= 2:
        result = [QUOTE, NIL]
        for argument in reversed(arguments):
            result = [CONS, logical_term(argument), result]
        return result
    if head == MV_LET and len(arguments) in (3, 4):
        translated = logical_mv_let(arguments)
        if translated is not None:
            return translated
    if head == LET and len(arguments) == 2:
        bindings, body = arguments
        if (isinstance(bindings, list) and len(bindings) == 1
                and isinstance(bindings[0], list) and len(bindings[0]) == 2 and bindings[0][0] == STATE):
            result = logical_term(body)
            extras = [var for var in term_variables(result) if var != STATE]
            return [[LAMBDA, [STATE, *extras], result], logical_term(bindings[0][1]), *extras]
    if head == SYNP and len(arguments) == 3:
        data = arguments[2]
        if (isinstance(data, list) and len(data) == 2
                and data[0] == [LAMBDA, [SYNP_DATA], SYNP_DATA] and unquote(data[1]) is not None):
            arguments[2] = data[1]
    return [logical_term(head), *(logical_term(argument) for argument in arguments)]


def definition(args):
    """The ruler extenders and the definition carried by a DEFUN."""
    if len(args) < 3:
        return None
    name, formals, *declarations, body = args
    rulers = NIL
    for declaration in declarations:
        if not isinstance(declaration, list) or declaration[0] != symbol(CL, b"DECLARE"):
            return None
        for spec in declaration[1:]:
            if isinstance(spec, list) and spec[0] == symbol(ACL2, b"XARGS"):
                for key, value in zip(spec[1::2], spec[2::2]):
                    if key == keyword(b"RULER-EXTENDERS"):
                        rulers = value
    return rulers, [name, formals, logical_term(body)]


def constraint(args):
    """The signatures and formulas carried by a nonempty ENCAPSULATE."""
    if not args or not isinstance(args[0], list):
        return None
    signatures, *events = args
    fns, formulas = [], []
    markers = symbol(CL, b"*"), STATE
    options = keyword(b"FORMALS"), keyword(b"GUARD")
    for sig in signatures:
        if (not isinstance(sig, list) or len(sig) not in (3, 5, 7)
                or not isinstance(sig[0], list) or sig[1] != symbol(ACL2, b"=>")):
            return None
        keys = sig[3::2]
        if any(key not in options for key in keys) or (len(keys) == 2 and keys[0] == keys[1]):
            return None
        fn, *formals = sig[0]
        result = sig[2]
        values = result[1:] if isinstance(result, list) and len(result) >= 3 and result[0] == MV else [result]
        if any(marker not in markers for marker in (*formals, *values)):
            return None
        fns.append([fn, len(formals)])
    for event in events:
        if not isinstance(event, list):
            return None
        if event[0] == symbol(ACL2, b"LOCAL") and len(event) == 2:
            continue
        if (event[0] != symbol(ACL2, b"DEFTHM") or len(event) != 5
                or event[3:] != [keyword(b"RULE-CLASSES"), NIL]):
            return None
        formulas.append([event[1], logical_term(event[2])])
    return [fns, formulas or NIL]


def strengthened_variables(bound, free, packages):
    """The variables ACL2's GENERATE-VARIABLE-LST-SIMPLE gives a DEFCHOOSE."""
    if not isinstance(bound, list) or not (free == NIL or isinstance(free, list)):
        return None
    if free == NIL:
        return NIL
    if not all(symbolp(var) for var in bound + free):
        return None
    avoid = set(bound + free)
    result = []
    packages = packages or {}
    for _, package, name in free:
        if package in (CL, KEYWORD):
            package = ACL2
        imports = imports_of(packages, package)
        suffix = FINAL_DIGITS.search(name)
        prefix = name[:suffix.start()]
        if not prefix or prefix.startswith((b"*", b"&")):
            prefix = b"V" + prefix
        number = int(suffix.group() or b"0") + 1
        while True:
            fresh_name = prefix + str(number).encode("ascii")
            var = imports.get(fresh_name, symbol(package, fresh_name))
            legal_cl_name = (fresh_name in imports_of(packages, ACL2)
                             and fresh_name not in SUFFIXED_CL_SPECIALS)
            if (var not in avoid and var[1] != KEYWORD
                    and (var[1] != CL or legal_cl_name)):
                break
            number += 1
        result.append(var)
        avoid.add(var)
    return result


def table_record(args):
    if len(args) != 3:
        return None
    table, key, value = args
    if table != symbol(ACL2, b"BOYMOO-PROGRAM"):
        return None
    if key == keyword(b"ENTRY"):
        entry = unquote(value)
        if symbolp(entry):
            return b"entry", [entry]
    if key == keyword(b"TARGET") and value in (keyword(b"X64"), keyword(b"LINUX")):
        return b"target", [value]
    if key == keyword(b"HEAP-LIMIT") and isinstance(value, int):
        return b"heap-limit", [value]
    return None


def semantic(form, packages=None):
    """Decode a native event. Keep the raw form when it carries other data."""
    word, args = form
    if word == b"defpkg" and len(args) in (2, 5):
        imports = unquote(args[1])
        if imports is not None and len(args) == 2:
            return b"package", [args[0], imports]
        if imports is not None and args[2:] == [NIL, NIL, T]:
            return b"hidden-package", [args[0], imports]
    if word in (b"defthm", b"defaxiom") and len(args) == 4:
        rules = args[3]
        native_relation = word == b"defthm" and rules == keyword(b"WELL-FOUNDED-RELATION")
        if args[2] == keyword(b"RULE-CLASSES") and (rules == NIL or native_relation):
            kind = b"theorem" if word == b"defthm" else b"axiom"
            return kind, [args[0], logical_term(args[1])]
    if word == b"defmacro" and len(args) == 3 and args[1:] == [NIL, NIL]:
        return b"reserve", args[:1]
    if word in (b"defun", b"defund"):
        defined = definition(args)
        if defined is not None:
            return b"define", list(defined)
    if word == b"mutual-recursion" and args:
        definitions = []
        for fn in args:
            if not isinstance(fn, list) or fn[0] not in (symbol(CL, b"DEFUN"), symbol(ACL2, b"DEFUND")):
                return form
            defined = definition(fn[1:])
            if defined is None or (definitions and defined[0] != definitions[0]):
                return form
            if not definitions:
                definitions.append(defined[0])
            definitions.append(defined[1])
        return b"define", definitions
    if word == b"encapsulate":
        constrained = constraint(args)
        if constrained is not None:
            return b"constrain", constrained
    if word == b"defchoose" and len(args) >= 4:
        choice = args[:3] + [logical_term(args[3])]
        if len(args) == 4:
            return b"choose", choice + [NIL]
        if len(args) == 6 and args[4:] == [keyword(b"STRENGTHEN"), T]:
            fresh = strengthened_variables(args[1], args[2], packages)
            if fresh is not None:
                return b"choose", choice + [fresh]
    if word == b"defattach":
        if len(args) == 2:
            return b"attach", args
        if (len(args) == 3 and args[1:] == [keyword(b"SYSTEM-OK"), T]
                and isinstance(args[0], list) and len(args[0]) == 2
                and all(map(symbolp, args[0]))):
            return b"attach", args[0]
    if word == b"table":
        decoded = table_record(args)
        if decoded is not None:
            return decoded
    return form


def ground_records(forms):
    """Read the native declarations that construct the initial ground theory."""
    for form in forms:
        word, args = semantic(form)
        if word == b"defconst" and len(args) == 2:
            name, quoted = args
            data = unquote(quoted)
            if name == symbol(ACL2, b"*BOYMOO-PRIMITIVE-ARITIES*") and isinstance(data, list):
                for arity in data:
                    yield b"primitive", arity
                continue
            if name == symbol(ACL2, b"*COMMON-LISP-SPECIALS-AND-CONSTANTS*") and data is not None:
                yield b"specials", [data]
                continue
            if name == symbol(ACL2, b"*BOYMOO-INITIAL-NAMES*") and isinstance(data, list):
                yield b"initial-names", [data]
                continue
        if word == b"axiom":
            yield b"clause", args
            continue
        if word == b"theorem":
            name, formula = args
            if symbolp(name) and name[1] == ACL2 and name[2].startswith(b"BM-CLAUSE-"):
                alias = ("str", name[2][len(b"BM-CLAUSE-"):].lower())
                if isinstance(formula, list) and formula[0] == symbol(CL, b"OR"):
                    yield b"clause", [alias, *formula[1:]]
                else:
                    yield b"clause", [alias, formula]
                continue
        yield word, args


class Text:
    def __init__(self, data, packages):
        self.s, self.i, self.packages, self.current = data, 0, packages, None
        self.native = False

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
        imports = imports_of(self.packages, self.current)
        return self.visible(imports.get(name, symbol(self.current, name)))

    def visible(self, sym):
        package = self.packages.get(sym[1])
        if self.native and package and package[0]:
            raise Bad("a symbol in a hidden package")
        return sym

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
            if p not in self.packages and p not in STARTUP_PACKAGES:
                raise Bad("a symbol whose package is not declared")
            if name in imports_of(self.packages, p):
                raise Bad("a symbol written with a package that imports a symbol of its name")
            return self.visible(symbol(p, name))
        if not barred:
            n = number(p)
            if n is not None:
                return n
            if number_like(p):
                raise Bad("a run of characters like a number that is not the text of one")
        return self.bare(p)

    def form(self):                      # (word datum ...), from its (
        self.i += 1
        qualifier = None
        for package in (ACL2, CL):
            prefix = package + b"::"
            if self.s.startswith(prefix, self.i):
                self.i += len(prefix)
                qualifier = package
                break
        j = self.i
        while self.peek() in WORD:
            self.i += 1
        word, args = self.s[j:self.i], []
        if not word:
            if self.peek() in WHITE:
                raise Bad("whitespace after an opening parenthesis")
            self.bad("a form that does not begin with a word of lower-case letters and hyphens")
        home = EVENT_HOME.get(word)
        # LOCAL also heads the prover's source-event records.
        self.native = home is not None and word != b"local"
        if qualifier is not None and (home is None or qualifier not in (ACL2, home)):
            raise Bad("an event head with a package that does not name that event")
        if home is not None and qualifier is None and self.current not in (None, ACL2, home):
            if imports_of(self.packages, self.current).get(word.upper()) != symbol(home, word.upper()):
                raise Bad("a bare event head not imported by the current package")
        while self.peek() != 41:
            if self.peek() not in WHITE:
                self.bad("a word or datum followed by a byte that is neither whitespace nor )")
            self.separator()
            args.append(self.datum())
        self.i += 1
        if word == b"local" and len(args) == 1 and isinstance(args[0], list):
            self.native = True
            todo = args[:]
            while todo:
                value = todo.pop()
                if isinstance(value, list):
                    todo.extend(value)
                elif symbolp(value):
                    self.visible(value)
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
    if name not in packages and name not in STARTUP_PACKAGES:
        raise Bad("an in-package statement whose package is not declared")
    if name in packages and packages[name][0]:
        raise Bad("an in-package statement whose package is hidden")
    return name


def initial():
    """Explicit imports start with the package records of the ground theory."""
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
            # Observation records also describe the packages their data use.
            if word in (b"defpkg", b"package", b"hidden-package"):
                declared_word, declared_args = semantic((word, args), packages)
                duplicate_imports(declared_word, declared_args)
                declare(declared_word, declared_args, packages)
            if word == b"in-package":
                t.current = in_package(args, packages)
                following = n
            else:
                following = n + 1
        except Bad as e:
            raise ReadError(n, str(e))
        if word != b"in-package":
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


def bare_test(packages, current=ACL2):
    """The test whether a symbol is written bare in the current package
    CURRENT (spec/formats.md, section 2): reading its name alone in CURRENT
    gives the symbol itself, which is the symbol of that name that CURRENT
    imports, or else CURRENT's own symbol of that name; and the name, if it
    is written as itself, reads as no number and is not refused as one."""
    if current not in packages:
        raise ValueError("bare_test: the package %s is not declared" % current.decode("latin-1"))
    imports, known = imports_of(packages, current), {}

    def test(x):
        answer = known.get(x)
        if answer is None:
            name = x[2]
            answer = (imports.get(name, symbol(current, name)) == x
                      and not (name and all(c in PLAIN for c in name)
                               and (number(name) is not None or number_like(name))))
            known[x] = answer
        return answer
    return test


IN_ACL2 = b'(in-package "ACL2")\n'


def atom(x, bare=None):
    if isinstance(x, int) or x[0] == "ratio":
        return rational(x)
    if x[0] == "str":
        return b'"' + escape(x[1], 34) + b'"'
    if x[0] == "char":
        return b"#\\" + bytes([x[1]])
    if x[0] == "complex":
        return b"#C(" + rational(x[1]) + b" " + rational(x[2]) + b")"
    if bare is not None and bare(x):
        return part(x[2])
    return part(x[1]) + b"::" + part(x[2])


def write(x, bare=None):
    """The canonical text of the datum X, or with BARE, a test from
    bare_test, its text with each symbol that passes the test written by its
    name alone. It keeps its own stack, so that a datum nested any number of
    levels deep is written."""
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
            out.append(atom(y, bare))
    return b"".join(out)


def canonical(fs, bare=None):
    return b"".join(b"(" + b" ".join([word] + [write(a, bare) for a in args]) + b")\n"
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
