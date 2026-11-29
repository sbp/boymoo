"""Checks what core.native writes against expected outputs and the reference runner.

Run from the root of the repository:
    python3 bootstrap/test/programs.py CORE RUNNER GROUND

CORE is a command that runs core.native. RUNNER is the reference runner of the
repository, build/runner/boymoo-run, and GROUND the file spec/ground.txt that
it is given. core.native exits with status 0 when it has written its value, 2
where its input is not program text that it reads, and 4 where a value falls
outside the data that it holds. The cases, in bootstrap/test/cases/, are in
three groups:

- Three programs, each with its expected output: natives.input, which makes
  4,269 checks of the functions that core.native computes itself and writes o
  for each that holds; sha256.input; and small.input.
- The 215 programs of numbers.txt, one on each line, and the wide-integer
  cases below. The runner computes each value. For a fraction or complex
  rational, core.native must stop with status 4. For each other value,
  core.native must compute a value equal to the runner's canonical result.
- 21 cases of the reader, made below. Each is a program that quotes one
  datum, and the text of that datum must be read as spec/formats.md says.
  Where the text is in the format, core.native and the runner must both give
  the value "ok", unless the datum is a number that core.native does not hold,
  where core.native must stop with status 4. Where the text is not in the
  format, or is a symbol written without its package, which neither reads
  since these programs set no current package, both must stop with status 2.
  bootstrap/test/text.py checks the rest of the text of programs: layout,
  comments, bytes, atoms, the current package and the entry statement.
"""
import re
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path

CASES = Path(__file__).parent / 'cases'
NIL = b'COMMON-LISP::NIL'
Q = b'COMMON-LISP::QUOTE'
UNREAD = b'core: the input is not program text that core reads\n'
NOT_INTEGER = b'core: a number that is not an integer\n'

# What a reader case must give: the value "ok", a stop because the text is
# not read (it is not in the format, or it is a symbol without its package),
# or a stop because the datum is a number that core.native does not hold.
OK, UNFORMATTED, OUTSIDE = 'ok', 'not read', 'outside the data'


def run(cmd, data, timeout=600):
    try:
        p = subprocess.run(cmd, input=data, capture_output=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return 'timeout', b'', b''


def on_runner(runner, ground, program, entry, arg):
    """Runs the program on the runner: the value of (ENTRY 'ARG), with ARG a string."""
    with tempfile.NamedTemporaryFile(suffix='.program') as f:
        f.write(program)
        f.flush()
        term = b'(' + entry + b' (' + Q + b' "' + arg + b'"))\n'
        return run(runner + ['-j', '-p', ground, f.name], term, timeout=60)


def quoted(data):
    """A program whose entry, ACL2::F, gives its argument when DATA is not nil."""
    return (b'(define ' + NIL + b' (ACL2::F (ACL2::X) (COMMON-LISP::IF (' + Q + b' ' + data +
            b') ACL2::X (' + Q + b' ""))))\n')


def reader_cases():
    """The reader cases, as (name, program, what it must give)."""
    for data, want in [(b'#Z', UNFORMATTED), (b'#C(1 2)', OUTSIDE), (b'#\\A', OK), (b'#?', UNFORMATTED),
                       (b'#\\GG', UNFORMATTED), (b'()', UNFORMATTED), (b'(1 (2 . 3) . 4)', OK),
                       (b'(1 . 2 3)', UNFORMATTED), (b'"\x80"', OK), (b'1/2', OUTSIDE),
                       (b'ABC', UNFORMATTED), (b'ABC:D', UNFORMATTED)]:
        yield data.decode('ascii', 'backslashreplace'), quoted(data), want
    yield 'a list 130 deep closed 129 times', quoted(b'(' * 130 + b'7' + b')' * 129), UNFORMATTED
    for n in [129, 130, 5000, 50000]:
        yield f'a list {n} deep', quoted(b'(' * n + b'7' + b')' * n), OK
    prefix = b'(define ' + NIL + b' (ACL2::G (ACL2::X) ACL2::X) (ACL2::F (ACL2::X) '
    for n in [130, 5000]:
        yield f'a term {n} deep', prefix + b'(ACL2::G ' * n + b'ACL2::X' + b')' * n + b'))\n', OK
    yield 'a list of 10,000 elements', quoted(b'(' + b'1 ' * 10000 + b'1)'), OK
    yield "a list 5,000 deep after ' . '", quoted(b'(1 . ' * 5000 + b'2' + b')' * 5000), UNFORMATTED


def number_cases():
    """Returns programs that operate on integer literals across multiple limbs."""
    big = (1 << 257) - 1
    other = (1 << 129) + 3
    for operator, args in [
        ('ACL2::BINARY-+', (big, 1)),
        ('ACL2::BINARY-+', (big, -big)),
        ('ACL2::BINARY-+', (-big, other)),
        ('ACL2::BINARY-+', (-big, -other)),
        ('ACL2::BINARY-*', (big, -other)),
        ('ACL2::BINARY-*', (-big, -1)),
        ('ACL2::UNARY--', (-big,)),
        ('ACL2::UNARY-/', (-big,)),
        ('ACL2::BINARY-LOGXOR', (big, -other)),
        ('ACL2::BINARY-LOGXOR', (-big, -other)),
        ('ACL2::BINARY-LOGXOR', (big, big)),
        ('COMMON-LISP::ASH', (big, 33)),
        ('COMMON-LISP::ASH', (-big, -32)),
        ('COMMON-LISP::ASH', (-big, -33)),
        ('COMMON-LISP::ASH', (-big, -other)),
        ('COMMON-LISP::ASH', (big, -other)),
        ('COMMON-LISP::ASH', (0, other)),
        ('COMMON-LISP::<', (-big, -other)),
        ('COMMON-LISP::<', (big, other)),
        ('COMMON-LISP::<', (big - 1, big)),
        ('COMMON-LISP::INTEGERP', (-big,)),
        ('COMMON-LISP::NUMERATOR', (-big,)),
        ('COMMON-LISP::DENOMINATOR', (-big,)),
        ('COMMON-LISP::REALPART', (big,)),
        ('COMMON-LISP::IMAGPART', (big,)),
        ('COMMON-LISP::COMPLEX', (big, 0)),
        ('COMMON-LISP::CODE-CHAR', (other,)),
        ('COMMON-LISP::CHAR', ('"ab"', -other)),
        ('COMMON-LISP::CHAR', ('"ab"', other)),
        ('COMMON-LISP::SUBSEQ', ('"ab"', other, other + 3)),
        ('COMMON-LISP::SUBSEQ', ('(1 2)', other, other + 3)),
        ('COMMON-LISP::SUBSEQ', ('(1 2)', other, NIL.decode())),
    ]:
        arguments = b''.join(b' (' + Q + b' ' + str(a).encode() + b')' for a in args)
        yield b'(define ' + NIL + b' (ACL2::MAIN (ACL2::TEXT) (' + operator.encode() + arguments + b')))\n'


def check_value(program, value):
    """Returns an entry program that compares ACL2::MAIN's result with VALUE."""
    return (program + b'(define ' + NIL + b' (ACL2::CHECK (ACL2::TEXT) '
            b'(COMMON-LISP::IF (COMMON-LISP::EQUAL (ACL2::MAIN ACL2::TEXT) (' + Q + b' ' + value +
            b')) (' + Q + b' "ok") (' + Q + b' "differs"))))\n(entry ACL2::CHECK)\n')


def main():
    core = shlex.split(sys.argv[1])
    runner = shlex.split(sys.argv[2])
    ground = sys.argv[3]
    failures = 0

    for source, answer in [('natives.input', 'natives.out'), ('sha256.input', 'sha256.out'),
                           ('small.input', 'small.expected')]:
        want = (0, (CASES / answer).read_bytes(), b'')
        got = run(core, (CASES / source).read_bytes())
        ok = got == want
        failures += not ok
        print('ok  ' if ok else 'FAIL', source, len(want[1]), 'bytes expected')

    programs = (CASES / 'numbers.txt').read_bytes().splitlines(keepends=True) + list(number_cases())
    bad = 0
    values = unsupported = 0
    for program in programs:
        r = on_runner(runner, ground, program, b'ACL2::MAIN', b'')
        value = r[1][:-1]
        if r[0] != 0:
            got = ()
            ok = False
        elif value.startswith(b'#C(') or re.fullmatch(rb'-?[0-9]+/[0-9]+', value):
            unsupported += 1
            got = run(core, program + b'(entry ACL2::MAIN)\n')
            ok = got == (4, b'', NOT_INTEGER)
        else:
            values += 1
            got = run(core, check_value(program, value))
            ok = got == (0, b'ok', b'')
        if not ok:
            bad += 1
            if bad <= 3:
                print('  differs:', program[:120], 'core.native:', got, 'runner:', r)
    failures += bad
    print('ok  ' if not bad else 'FAIL', len(programs), 'numeric programs,', values, 'values,',
          unsupported, 'noninteger stops,', bad, 'differ')

    cases = list(reader_cases())
    bad = 0
    for name, program, want in cases:
        got = run(core, program + b'(entry ACL2::F)\nok')
        r = on_runner(runner, ground, program, b'ACL2::F', b'ok')
        if want == OK:
            ok = got == (0, b'ok', b'') and r[:2] == (0, b'"ok"\n')
        elif want == OUTSIDE:
            ok = got == (4, b'', NOT_INTEGER) and r[:2] == (0, b'"ok"\n')
        else:
            ok = got == (2, b'', UNREAD) and r[0] == 2
        if not ok:
            bad += 1
            print('  differs:', name, 'must be', want + ';', 'core.native:', got[0], got[1][:20], got[2].strip(),
                  'runner:', r[0], r[1].strip()[:20], r[2].strip()[-80:])
    failures += bad
    print('ok  ' if not bad else 'FAIL', len(cases), 'reader cases,', bad, 'differ')
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()
