"""Checks that core.native reads program text as spec/formats.md gives it.

Run from the root of the repository:
    python3 bootstrap/test/text.py CORE RUNNER

CORE is a command that runs core.native. RUNNER is the reference runner of the
repository, build/runner/boymoo-run. Both start with ACL2's initial packages
and definitions.

Each case is an input to core.native: program text, whose last statement is
the entry statement, and then the rest of the input, which core.native gives
to the entry function as a string. A case says what core.native must do: write
a value, or stop with a status (2 where the input is not program text that it
reads, 4 where a datum is a number that it does not hold).

The cases cover the layout of program text (whitespace is a run of spaces,
line feeds and comments, and a statement ends where its outermost parenthesis
closes); comments; the bytes allowed (any byte inside a string, a part between
bars or a character, and elsewhere a line feed or 32 to 126); the text of
strings, parts between bars and characters; symbols written without their
package, which core.native reads against the current package that an
in-package statement sets; the text of numbers, which decides whether a run of
plain characters is a number, an error or a symbol; the dot of a dotted list;
and where the rest of the input begins: after the line feed that ends the line
on which the entry statement ends.

Where a case allows it, the runner is given the program text before the entry
statement too, with the term (ACL2::F (QUOTE "ok")), and must agree: the same
value where core.native writes one, and status 2 where core.native stops with
status 2.
"""
import shlex
import subprocess
import sys
import tempfile

NIL = b'COMMON-LISP::NIL'
Q = b'COMMON-LISP::QUOTE'
IF = b'COMMON-LISP::IF'
EQUAL = b'COMMON-LISP::EQUAL'
ENTRY_HEAD = b'(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY'
IDENTITY = b'(defun ACL2::F (ACL2::X) ACL2::X)'
UNREAD = b'core: the input is not program text that core reads\n'
NO_ENTRY = b'core: the input has no entry statement\n'
NOT_INTEGER = b'core: a number that is not an integer\n'
NO_PACKAGE = b'no value: the package has no visible declaration\n'
HIDDEN = b'core: a symbol belongs to a hidden package\n'

IN_ACL2 = b'(in-package "ACL2")\n'


def entry(symbol):
    """The entry event for SYMBOL."""
    return ENTRY_HEAD + b' (' + Q + b' ' + symbol + b'))'


ENTRY = entry(b'ACL2::F')


def same(written, canonical):
    """A definition of ACL2::F that gives its argument when the datum written as WRITTEN is
    the datum whose canonical text is CANONICAL, and the string "differs" otherwise."""
    return (b'(defun ACL2::F (ACL2::X) (' + IF + b' (' + EQUAL + b' (' + Q + b' ' + written +
            b') (' + Q + b' ' + canonical + b')) ACL2::X (' + Q + b' "differs")))\n')


def quoting(written):
    """A definition of ACL2::F that quotes the datum written as WRITTEN and gives its argument."""
    return same(written, written)


def giving(written):
    """A definition of ACL2::F that gives the string written as WRITTEN, or the string of the
    characters of the list written as WRITTEN."""
    if written.startswith(b'"'):
        return b'(defun ACL2::F (ACL2::X) (' + Q + b' ' + written + b'))\n'
    return (b'(defun ACL2::F (ACL2::X) (COMMON-LISP::COERCE (' + Q + b' ' + written + b') (' +
            Q + b' COMMON-LISP::STRING)))\n')


VALUE, STATUS = 'value', 'status'
REST = b'\nok'


def case(name, program, want, tail=ENTRY + REST, packages=b'', runner=True):
    """A case: core.native is given PACKAGES, PROGRAM and TAIL, and must give WANT, which is
    ('value', BYTES) or ('status', N, MESSAGE); where RUNNER is true, the runner is given
    PACKAGES and PROGRAM, before the entry statement."""
    return name, packages, program, tail, want, runner


def cases():
    unread = (STATUS, 2, UNREAD)
    ok = (VALUE, b'ok')
    d = IDENTITY + b'\n'

    # Layout.
    yield case('layout: a definition over several lines, indented',
               b'(defun ACL2::F (ACL2::X)\n  (' + IF + b' ACL2::X\n    ACL2::X\n'
               b'    ACL2::X))\n', ok)
    yield case('layout: blank lines before, between and after statements', b'\n\n' + d + b'\n\n' + d + b'\n\n', ok)
    yield case('layout: two statements on one line', IDENTITY + b' ' + d, ok)
    yield case('layout: the entry statement on the line of another statement', IDENTITY + b' ', ok)
    yield case('layout: runs of spaces and line feeds between data and around a dot',
               same(b'(1   2\n\n  (3 .  \n  4))', b'(1 2 (3 . 4))'), ok)
    yield case('layout: whitespace after an opening parenthesis',
               b'( defun ACL2::F (ACL2::X) ACL2::X)\n', unread)
    yield case('layout: whitespace before a closing parenthesis',
               b'(defun ACL2::F (ACL2::X) ACL2::X )\n', unread)
    yield case('layout: whitespace after an opening parenthesis inside a datum', quoting(b'( 1 2)'), unread)
    yield case('layout: whitespace before a closing parenthesis inside a datum', quoting(b'(1 2\n)'), unread)
    yield case('layout: two statements with no whitespace between them', IDENTITY + d, unread)
    yield case('layout: two elements of a list with no whitespace between them', quoting(b'((1)(2))'), unread)
    yield case('layout: a word and its first datum with no whitespace between them',
               b'(defun(ACL2::F (ACL2::X) ACL2::X))\n', unread)
    yield case('layout: a statement unfinished at the end of the input',
               d + b'(defun ACL2::F (ACL2::X) ACL2::X\n', unread, tail=b'')
    yield case('layout: an atom at the top level', d + b'ACL2::Y\n', unread)
    yield case('layout: a closing parenthesis at the top level', d + b')\n', unread)
    yield case('layout: a tab between data', b'(defun ACL2::F\t(ACL2::X) ACL2::X)\n', unread)
    yield case('layout: a carriage return before a line feed', IDENTITY + b'\r\n', unread)

    # Comments.
    yield case('comment: lines of comment before, between and after statements',
               b'; one\n' + d + b';two\n; three\n' + d + b'; four\n', ok)
    yield case('comment: after a statement on its line', IDENTITY + b' ; a note\n', ok)
    yield case('comment: directly after a statement', IDENTITY + b'; a note\n', ok)
    yield case('comment: between two data of a statement',
               b'(defun ACL2::F ; a note\n(ACL2::X) ACL2::X)\n', ok)
    yield case('comment: between two elements of a datum, directly after an atom',
               same(b'(1; a note\n 2 ;another\n 3)', b'(1 2 3)'), ok)
    yield case('comment: on both sides of a dot', same(b'(1 ; a note\n . ;another\n 2)', b'(1 . 2)'), ok)
    yield case('comment: a semicolon in a string is a character of it', giving(b'"a;b"'), (VALUE, b'a;b'))
    yield case('comment: a semicolon between bars is a character of the name', quoting(b'ACL2::|a;b|'), ok)
    yield case('comment: a semicolon as a character', giving(b'(#\\; #\\a)'), (VALUE, b';a'))
    yield case('comment: a comment at the end of a list, with no line feed before the parenthesis',
               quoting(b'(1 ; a note)'), unread)
    yield case('comment: #| is not a comment', b'#| a note |#\n' + d, unread)

    # Bytes outside strings, parts between bars and characters.
    yield case('bytes: a tab in a comment', d + b'; a\tnote\n', unread)
    yield case('bytes: a tab in a comment after the last statement before the entry',
               IDENTITY + b' ; a\tnote\n', unread)
    yield case('bytes: the byte 128 in a comment', d + b'; a\x80note\n', unread)
    yield case('bytes: the byte 0 between statements', d + b'\x00\n', unread)

    # Strings, parts between bars and characters.
    yield case('atom: " and backslash in a string', giving(b'"a\\"b\\\\c"'), (VALUE, b'a"b\\c'))
    yield case('atom: raw bytes in a string', giving(b'"a\nb\tc\rd\x00e\x80f\xffg"'),
               (VALUE, b'a\nb\tc\rd\x00e\x80f\xffg'))
    yield case('atom: a backslash before another character in a string', quoting(b'"a\\qb"'), unread)
    yield case('atom: a hexadecimal escape in a string', quoting(b'"a\\22b"'), unread)
    yield case('atom: a string unfinished at the end of the input', b'(defun ACL2::F (ACL2::X) "ab',
               unread, tail=b'')
    yield case('atom: characters that are delimiters elsewhere',
               giving(b'(#\\  #\\( #\\) #\\; #\\" #\\| #\\\\ #\\\n #\\\t #\\\x00 #\\\xff)'),
               (VALUE, b' ();"|\\\n\t\x00\xff'))
    yield case('atom: a character last in a list', giving(b'(#\\a)'), (VALUE, b'a'))
    yield case('atom: a character followed by a comment', giving(b'(#\\a;note\n #\\b)'), (VALUE, b'ab'))
    yield case('atom: a character written in hexadecimal', quoting(b'#\\41'), unread)
    yield case('atom: a character written by its name', quoting(b'#\\Space'), unread)
    yield case('atom: a character followed by a string', quoting(b'(#\\a"b")'), unread)
    yield case('atom: | and backslash between bars', same(b'ACL2::|a\\|b\\\\c|', b'ACL2::|a\\|b\\\\c|'), ok)
    yield case('atom: raw bytes between bars', quoting(b'ACL2::|a\tb\x7fc\nd|'), ok)
    yield case('atom: a backslash before another character between bars', quoting(b'ACL2::|a\\qb|'), unread)
    yield case('atom: a hexadecimal escape between bars', quoting(b'ACL2::|a\\7Cb|'), unread)
    long_string = b'abc' * 400000
    yield case('atom: a string with 1,200,000 bytes', giving(b'"' + long_string + b'"'), (VALUE, long_string))

    # Symbols written without their package, and the current package.
    yield case('symbol: lower case without bars',
               b'(defun ACL2::F (ACL2::X) (COMMON-LISP::CAR (car ACL2::X)))\n', unread)
    yield case('symbol: without its package, before any in-package statement',
               b'(defun ACL2::F (ACL2::X) X)\n', unread)
    yield case('symbol: in the current package', IN_ACL2 + same(b'X', b'ACL2::X'), ok)
    yield case('symbol: imported into the current package', IN_ACL2 + same(b'CAR', b'COMMON-LISP::CAR'), ok)
    yield case('symbol: lower case between bars', IN_ACL2 + same(b'|x y|', b'ACL2::|x y|'), ok)
    yield case('symbol: the empty name', IN_ACL2 + same(b'||', b'ACL2::||'), ok)
    yield case('symbol: needless bars without a package', IN_ACL2 + quoting(b'|X|'), unread)
    yield case('symbol: needless bars with a package', quoting(b'ACL2::|X|'), unread)
    yield case('symbol: a single colon', quoting(b'ACL2:X'), unread)
    yield case('symbol: written with a package that imports a symbol of its name', quoting(b'ACL2::CAR'), unread)
    yield case('symbol: written with its package before that package imports a symbol of its name',
               quoting(b'P::CAR') + b'(defpkg "P" (' + Q + b' (COMMON-LISP::CAR)))\n', unread)
    yield case('symbol: written with its own package, which another package imports',
               same(b'COMMON-LISP::CAR', b'COMMON-LISP::CAR'), ok)
    yield case('symbol: a program written with symbols without their package',
               IN_ACL2 + b'(defun F (X) (IF (EQUAL (QUOTE (A . B)) (QUOTE (ACL2::A . ACL2::B)))\n'
               b'  (CAR (CONS X X)) (QUOTE "differs")))\n', ok)
    yield case('in-package: two packages in turn',
               b'(in-package "COMMON-LISP")\n(defun ACL2::G (ACL2::X) (IF (EQUAL (QUOTE CAR) (QUOTE '
               b'COMMON-LISP::CAR)) ACL2::X (QUOTE "differs")))\n' + IN_ACL2 +
               b'(defun F (X) (IF (EQUAL (QUOTE Y) (QUOTE ACL2::Y)) (G X) (QUOTE "differs")))\n', ok)
    yield case('in-package: last before the entry statement', d + IN_ACL2, ok)
    yield case('in-package: a package with no package statement', b'(in-package "NO-SUCH-PACKAGE")\n' + d, unread)
    yield case('in-package: a package before its package statement', b'(in-package "P")\n(defpkg "P" (' + Q + b' ' + NIL + b'))\n' + d, unread)
    yield case('in-package: a hidden package', b'(in-package "H")\n' + d, unread,
               packages=b'(defpkg "H" (' + Q + b' ' + NIL + b') ' + NIL + b' ' + NIL + b' COMMON-LISP::T)\n',
               runner=False)
    yield case('in-package: a symbol, not a string', b'(in-package ACL2::X)\n' + d, unread)
    yield case('in-package: two data', b'(in-package "ACL2" "ACL2")\n' + d, unread)

    # Package operations use the declarations in program text.
    package = b'(defpkg "P" (' + Q + b' (COMMON-LISP::CAR COMMON-LISP::CDR)))\n'
    hidden = package[:-2] + b' ' + NIL + b' ' + NIL + b' COMMON-LISP::T)\n'
    imports = b'(ACL2::PKG-IMPORTS (' + Q + b' "P"))'
    witness = b'(ACL2::PKG-WITNESS (' + Q + b' "P"))'
    checks = (b'(defun ACL2::F (ACL2::X) (' + IF + b' (' + EQUAL + b' ' + imports +
              b' (' + Q + b' (COMMON-LISP::CAR COMMON-LISP::CDR))) (' + IF + b' (' + EQUAL + b' ' + witness +
              b' (' + Q + b' P::ACL2-PKG-WITNESS)) ACL2::X (' + Q + b' "witness")) (' + Q + b' "imports")))\n')
    yield case('package: the import order and witness of a visible package', checks, ok,
               packages=package, runner=False)
    unordered = b'(defpkg "P" (' + Q + b' (COMMON-LISP::CDR COMMON-LISP::CAR)))\n'
    yield case('package: imports must be in stored order', d, unread, packages=unordered)
    yield case('package: an ASCII lower-case name', d, unread,
               packages=b'(defpkg "Mixed" (' + Q + b' ' + NIL + b'))\n')
    yield case('package: a Latin-1 lower-case name', d, unread,
               packages=b'(defpkg "P-\xe0" (' + Q + b' ' + NIL + b'))\n')
    yield case('package: the reserved LISP name', d, unread,
               packages=b'(defpkg "LISP" (' + Q + b' ' + NIL + b'))\n')
    yield case('package: the reserved ACL2 prefix', d, unread,
               packages=b'(defpkg "ACL2_*1*_BOOT-PROBE" (' + Q + b' ' + NIL + b'))\n')
    yield case('package: the same declaration makes a hidden package visible', checks, ok,
               packages=hidden + package, runner=False)
    yield case('package: a literal symbol of a hidden package', quoting(b'P::X'),
               (STATUS, 2, HIDDEN), packages=hidden)
    imports_only = b'(defun ACL2::F (ACL2::X) ' + imports + b')\n'
    yield case('package: imports of a hidden package', imports_only, (STATUS, 1, NO_PACKAGE),
               packages=hidden, runner=False)
    only_witness = b'(defun ACL2::F (ACL2::X) (ACL2::SYMBOL-PACKAGE-NAME ' + witness + b'))\n'
    yield case('package: witness of an undeclared package', only_witness, (STATUS, 1, NO_PACKAGE), runner=False)
    yield case('definition: an occupied startup name', b'(defun ACL2::DEFUN-FN (ACL2::X) ACL2::X)\n' + d, unread)

    # Numbers, and runs of plain characters that are not the text of a number: an error
    # where the run holds a digit and begins with a digit, +, -, ., ^ or _, or is made only
    # of dots, and otherwise a symbol without its package.
    for text in [b'007', b'-0', b'+5', b'2/4', b'1/1', b'0/5', b'1/-2', b'1+', b'1.', b'1.5', b'.5', b'1E2',
                 b'1A', b'_1', b'^1', b'-1A', b'..']:
        yield case('number: ' + text.decode() + ' is neither a number nor a symbol', IN_ACL2 + quoting(text),
                   unread)
    yield case('number: .. in a list is neither a number nor a symbol',
               IN_ACL2 + quoting(b'(ACL2::A .. ACL2::B)'), unread)
    yield case('number: . among the data of a statement is neither a number nor a symbol',
               IN_ACL2 + d + b'(defattach . ACL2::G)\n', unread)
    for package, text in [(b'COMMON-LISP', b'-'), (b'COMMON-LISP', b'+'), (b'ACL2', b'*FOO*'), (b'ACL2', b'A.B'),
                          (b'COMMON-LISP', b'/='), (b'ACL2', b'A1')]:
        yield case('number: ' + text.decode() + ' is a symbol', IN_ACL2 + same(text, package + b'::' + text), ok)
    yield case('number: 1/2 is a fraction', quoting(b'1/2'), (STATUS, 4, NOT_INTEGER))
    yield case('number: -7/12 is a fraction', quoting(b'-7/12'), (STATUS, 4, NOT_INTEGER))
    yield case('number: -12 is an integer', same(b'-12', b'-12'), ok)
    big = 10 ** 150 + 1
    yield case('number: a reduced fraction with wide terms',
               quoting(str(big).encode() + b'/' + str(big + 1).encode()), (STATUS, 4, NOT_INTEGER))
    yield case('number: a fraction with a wide common factor',
               quoting(str(3 * big).encode() + b'/' + str(5 * big).encode()), unread)
    yield case('number: #C(1 2) is a complex rational', quoting(b'#C(1 2)'), (STATUS, 4, NOT_INTEGER))
    yield case('number: #C(1  2) has two spaces', quoting(b'#C(1  2)'), unread)
    yield case('number: #C(1 0) has the imaginary part 0', quoting(b'#C(1 0)'), unread)
    yield case('number: #C(2/4 1) has a fraction with a common factor', quoting(b'#C(2/4 1)'), unread)

    # Number literals in proof events and proof declarations.
    lemma = (b'(local (ACL2::DEFTHM ACL2::BOOT-FRACTION-IS-RATIONAL '
             b'(COMMON-LISP::RATIONALP (' + Q + b' 1/8)) KEYWORD::RULE-CLASSES ' + NIL + b'))\n')
    yield case('proof data: a fraction in a local theorem', lemma + d, ok)
    yield case('proof data: a noncanonical fraction in a local theorem', lemma.replace(b'1/8', b'2/4') + d,
               unread, runner=False)
    guard = (b'(COMMON-LISP::DECLARE (ACL2::XARGS KEYWORD::GUARD (' + EQUAL +
             b' (' + Q + b' #C(1/8 2)) (' + Q + b' #C(1/8 2))) KEYWORD::VERIFY-GUARDS ' + NIL + b'))')
    with_guard = b'(defun ACL2::F (ACL2::X) ' + guard + b' '
    yield case('proof data: a complex rational in a definition declaration', with_guard + b'ACL2::X)\n', ok)
    clique = (b'(mutual-recursion\n'
              b'  (COMMON-LISP::DEFUN ACL2::BOOT-ODD (ACL2::K) ' + guard + b'\n'
              b'    (' + IF + b' (ACL2::ZP ACL2::K) (' + Q + b' ' + NIL + b')\n'
              b'      (ACL2::BOOT-EVEN (ACL2::BINARY-+ ACL2::K (' + Q + b' -1)))))\n'
              b'  (COMMON-LISP::DEFUN ACL2::BOOT-EVEN (ACL2::K)\n'
              b'    (' + IF + b' (ACL2::ZP ACL2::K) (' + Q + b' COMMON-LISP::T)\n'
              b'      (ACL2::BOOT-ODD (ACL2::BINARY-+ ACL2::K (' + Q + b' -1))))))\n')
    yield case('proof data: a complex rational in a clique declaration', clique + d, ok)
    yield case('number: an executable fraction after a declaration',
               with_guard + b'(COMMON-LISP::CONS (' + Q + b' 1/8) ACL2::X))\n',
               (STATUS, 4, NOT_INTEGER))
    yield case('number: a fraction in a quoted declaration', quoting(b'(COMMON-LISP::DECLARE 1/8)'),
               (STATUS, 4, NOT_INTEGER))

    # The dot of a dotted list.
    yield case('dot: an element after the dot and its tail', quoting(b'(1 . 2 3)'), unread)
    yield case('dot: a list after the dot', quoting(b'(1 . (2))'), unread)
    yield case('dot: COMMON-LISP::NIL after the dot', quoting(b'(1 . ' + NIL + b')'), unread)
    yield case('dot: NIL after the dot, without its package', IN_ACL2 + quoting(b'(1 . NIL)'), unread)
    yield case('dot: a dot first in a list', quoting(b'(. 1)'), unread)
    yield case('dot: a dot last in a list', quoting(b'(1 .)'), unread)
    yield case('dot: a dot with no whitespace after it', quoting(b'(1 .2)'), unread)
    yield case('dot: () is not the empty list', quoting(b'()'), unread)

    # Where the rest of the input begins.
    yield case('entry: the rest begins after the line feed', d, (VALUE, b'hello\n'), tail=ENTRY + b'\nhello\n',
               runner=False)
    yield case('entry: spaces and a comment on its line', d, (VALUE, b'hello'),
               tail=ENTRY + b'   ; a note\nhello', runner=False)
    yield case('entry: a comment directly after it', d, (VALUE, b'hello'), tail=ENTRY + b';a note\nhello',
               runner=False)
    yield case('entry: laid out over several lines', d, (VALUE, b'hello'),
               tail=ENTRY_HEAD + b'\n  (' + Q + b' ACL2::F))\nhello',
               runner=False)
    yield case('entry: its function without its package', IN_ACL2 + d, (VALUE, b'hello'),
               tail=entry(b'F') + b'\nhello', runner=False)
    yield case('entry: its function without its package, before any in-package statement', d, unread,
               tail=entry(b'F') + b'\nhello', runner=False)
    yield case('entry: a comment on a later line is part of the rest', d, (VALUE, b'; data\nhello'),
               tail=ENTRY + b'\n; data\nhello', runner=False)
    yield case('entry: the rest may begin with whitespace', d, (VALUE, b'\n  hello'), tail=ENTRY + b'\n\n  hello',
               runner=False)
    yield case('entry: the rest may hold any byte', d, (VALUE, b'\t\r\x00\x80\xff'),
               tail=ENTRY + b'\n\t\r\x00\x80\xff', runner=False)
    yield case('entry: no line feed after it, so the rest is empty', d, (VALUE, b''), tail=ENTRY, runner=False)
    yield case('entry: a comment and no line feed after it, so the rest is empty', d, (VALUE, b''),
               tail=ENTRY + b' ; a note', runner=False)
    yield case('entry: another statement on its line', d, unread, tail=ENTRY + b' ' + d + b'hello', runner=False)
    yield case('entry: an atom on its line', d, unread, tail=ENTRY + b' hello\n', runner=False)
    yield case('entry: a tab on its line', d, unread, tail=ENTRY + b'\t\nhello', runner=False)
    yield case('entry: a tab in the comment on its line', d, unread, tail=ENTRY + b' ; a\tnote\nhello',
               runner=False)
    yield case('entry: no entry statement', d + b'; the end\n', (STATUS, 2, NO_ENTRY), tail=b'', runner=False)
    yield case('entry: an extra argument', d, unread, tail=ENTRY[:-1] + b' ACL2::F)\nhello', runner=False)
    twice = b'; a program that gives its input\n' + d + ENTRY + b' ; the entry\n'
    yield case('entry: a program followed by itself gives the second copy', b'', (VALUE, twice), tail=twice + twice,
               runner=False)


def run(cmd, data, timeout=60):
    try:
        p = subprocess.run(cmd, input=data, capture_output=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return 'timeout', b'', b''


def on_runner(runner, program):
    """The value of (ACL2::F (QUOTE "ok")) on the runner, given the program text PROGRAM."""
    with tempfile.NamedTemporaryFile(suffix='.program') as f:
        f.write(program)
        f.flush()
        return run(runner + ['-j', f.name], b'(ACL2::F (' + Q + b' "ok"))\n')


def text_of(string):
    """The text of a string datum, as the runner writes it, and a line feed."""
    return b'"' + string.replace(b'\\', b'\\\\').replace(b'"', b'\\"') + b'"\n'


def main():
    core = shlex.split(sys.argv[1])
    runner = shlex.split(sys.argv[2])
    all_cases = list(cases())
    core_bad = runner_bad = runner_count = 0
    for name, packages, program, tail, want, on_the_runner in all_cases:
        got = run(core, packages + program + tail)
        if want[0] == VALUE:
            ok = got == (0, want[1], b'')
        else:
            ok = got == (want[1], b'', want[2])
        if not ok:
            core_bad += 1
            print('FAIL', name)
            print('      core.native:', got[0], got[1][:60], got[2].strip()[:80])
            if want[0] == VALUE:
                print('      expected:', len(want[1]), 'bytes beginning', want[1][:60])
            else:
                print('      expected status:', want[1], want[2].strip())
        if not on_the_runner or want[0] == STATUS and want[1] != 2:
            continue
        runner_count += 1
        r = on_runner(runner, packages + program)
        if want[0] == VALUE:
            agrees = r[:2] == (0, text_of(want[1]))
        else:
            agrees = r[0] == 2
        if not agrees:
            runner_bad += 1
            print('RUNNER DIFFERS', name)
            print('      runner:', r[0], r[1][:60].strip(), r[2].strip()[-100:])
    print('ok  ' if not core_bad else 'FAIL', len(all_cases), 'cases on core.native,', core_bad, 'differ')
    print('ok  ' if not runner_bad else 'FAIL', runner_count, 'of them on the runner,', runner_bad, 'differ')
    sys.exit(1 if core_bad or runner_bad else 0)


if __name__ == '__main__':
    main()
