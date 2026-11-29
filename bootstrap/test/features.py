"""Checks lambdas, mbe, package operations, attach and define on core.native.

Run from the root of the repository:
    python3 bootstrap/test/features.py CORE RUNNER GROUND

CORE runs core.native.  RUNNER is the reference runner of the repository,
build/runner/boymoo-run, and GROUND the file spec/ground.txt that it is given.

Each case is a program whose entry, ACL2::MAIN, takes a string and gives
a string.  A case with an expected value must give it on both; a case
without one must stop on both, and the statuses are printed.
"""
import re
import shlex
import subprocess
import sys
import tempfile


def expand(text):
    """Writes cl:name and a:name as symbols of COMMON-LISP and ACL2, in capitals."""
    def symbol(m):
        return ('COMMON-LISP::' if m.group(1) == 'cl' else 'ACL2::') + m.group(2).upper()
    return re.sub(r'\b(cl|a):([a-z0-9+*/<>=-]+)', symbol, text).encode()


def chars(*terms):
    """A term whose value is the string of the characters with these codes."""
    out = "(cl:quote cl:nil)"
    for t in reversed(terms):
        out = f"(cl:cons (cl:code-char {t}) {out})"
    return f"(cl:coerce {out} (cl:quote cl:string))"


def define(*defs):
    return "(define cl:nil " + " ".join(defs) + ")"


def nested(k):
    body = chars("(a:binary-+ (cl:quote 40) a:x)")
    for _ in range(k):
        body = f"((cl:lambda (a:x) {body}) (a:binary-+ a:x (cl:quote 1)))"
    return f"((cl:lambda (a:x) {body}) (cl:quote 0))"


CASES = [
    ('lambda: two formals', [define("(a:main (a:s) ((cl:lambda (a:x a:y) " + chars("(a:binary-+ a:x a:y)") +
                                    ") (cl:quote 65) (cl:quote 1)))")], 'arg', 'B'),
    ('lambda: a formal of the same name inside', [define(
        "(a:main (a:s) ((cl:lambda (a:x) ((cl:lambda (a:x a:y) " + chars("a:x", "a:y") +
        ") (a:binary-+ a:x (cl:quote 1)) a:x)) (cl:quote 65)))")], 'arg', 'BA'),
    ('lambda: an argument of the caller', [define("(a:main (a:s) ((cl:lambda (a:a a:b) a:a) a:s (cl:quote 0)))")],
     'hello', 'hello'),
    ('lambda: no formals', [define('(a:main (a:s) ((cl:lambda cl:nil (cl:quote "zero"))))')], 'arg', 'zero'),
    ('lambda: inside a recursive function', [
        define("(a:f (a:n a:acc) (cl:if (cl:equal a:n (cl:quote 0)) a:acc ((cl:lambda (a:m a:acc a:n) "
               "(a:f a:m (cl:cons (cl:code-char (a:binary-+ (cl:quote 64) a:n)) a:acc))) "
               "(a:binary-+ a:n (cl:quote -1)) a:acc a:n)))"),
        define("(a:main (a:s) (cl:coerce (a:f (cl:quote 5) (cl:quote cl:nil)) (cl:quote cl:string)))")],
     'arg', 'ABCDE'),
    ('lambda: 60 deep', [define("(a:main (a:s) " + nested(60) + ")")], 'arg', chr(40 + 60)),
    ('lambda: in mutually recursive functions', [
        define("(a:ev (a:n) (cl:if (cl:equal a:n (cl:quote 0)) (cl:quote cl:t) "
               "((cl:lambda (a:m) (a:od a:m)) (a:binary-+ a:n (cl:quote -1)))))",
               "(a:od (a:n) (cl:if (cl:equal a:n (cl:quote 0)) (cl:quote cl:nil) "
               "((cl:lambda (a:m) (a:ev a:m)) (a:binary-+ a:n (cl:quote -1)))))"),
        define('(a:main (a:s) (cl:if (a:ev (cl:quote 10)) (cl:quote "even") (cl:quote "odd")))')],
     'arg', 'even'),
    ('mbe: the executable half is never run', [define(
        "(a:main (a:s) (a:return-last (cl:quote a:mbe1-raw) (a:no-such-function a:s) a:s))")], 'arg', 'arg'),
    ('mbe: a lambda in the logical half', [define(
        '(a:main (a:s) (a:return-last (cl:quote a:mbe1-raw) (cl:quote "exec") ((cl:lambda (a:x) a:x) a:s)))')],
     'arg', 'arg'),
    ('mbe: inside an mbe', [define(
        '(a:main (a:s) (a:return-last (cl:quote a:mbe1-raw) (cl:quote "e1") '
        '(a:return-last (cl:quote a:mbe1-raw) (cl:quote "e2") a:s)))')], 'arg', 'arg'),
    ('attach: a constrained function', [
        define("(a:main (a:s) (a:f a:s))"), "(attach a:f a:g)", define("(a:g (a:x) a:x)")], 'arg', 'arg'),
    ('attach: a chain', [
        "(attach a:f a:g)", "(attach a:g a:h)", define('(a:h (a:x) (cl:quote "chain"))'),
        define("(a:main (a:s) (a:f a:s))")], 'arg', 'chain'),
    ('attach: the later statement is in force', [
        "(attach a:f a:g)", "(attach a:f a:h)", define('(a:g (a:x) (cl:quote "g"))'),
        define('(a:h (a:x) (cl:quote "h"))'), define("(a:main (a:s) (a:f a:s))")], 'arg', 'h'),
    ('define: the later statement is in force', [
        define('(a:h (a:x) (cl:quote "first"))'), define('(a:h (a:x) (cl:quote "second"))'),
        define("(a:main (a:s) (a:h a:s))")], 'arg', 'second'),
    ('package operations on a non-string', [
        define('(a:main (a:s) (cl:if (a:pkg-imports (cl:quote 0)) (cl:quote "imports") '
               '(cl:if (cl:equal (a:pkg-witness (cl:quote 0)) (cl:quote a:acl2-pkg-witness)) '
               'a:s (cl:quote "witness"))))')], 'arg', 'arg'),
    ('stop: a cycle of attachments', [
        "(attach a:f a:g)", "(attach a:g a:f)", define("(a:main (a:s) (a:f a:s))")], 'arg', None),
    ('stop: a lambda body with a free variable', [define("(a:main (a:s) ((cl:lambda (a:x) a:s) (cl:quote 1)))")],
     'arg', None),
    ('stop: a lambda given too few arguments', [define("(a:main (a:s) ((cl:lambda (a:x a:y) a:x) (cl:quote 1)))")],
     'arg', None),
]


def run(cmd, data, timeout=60):
    try:
        p = subprocess.run(cmd, input=data, capture_output=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return 'timeout', b'', b''


def main():
    core = shlex.split(sys.argv[1])
    runner = shlex.split(sys.argv[2])
    ground = sys.argv[3]
    failures = 0
    for name, lines, arg, want in CASES:
        program = b''.join(expand(line) + b'\n' for line in lines)
        entry = b'(entry ACL2::MAIN)\n'
        c = run(core, program + entry + arg.encode())
        with tempfile.NamedTemporaryFile(suffix='.program') as f:
            f.write(program)
            f.flush()
            term = b'(ACL2::MAIN (COMMON-LISP::QUOTE "' + arg.encode() + b'"))\n'
            r = run(runner + ['-j', '-p', ground, f.name], term, timeout=10)
        r_value = r[1].strip()
        if r[0] == 0 and r_value.startswith(b'"') and r_value.endswith(b'"'):
            r_value = r_value[1:-1]
        if want is not None:
            w = want.encode()
            ok = c == (0, w, b'') and r[0] == 0 and r_value == w
        else:
            ok = c[0] not in (0, 'timeout') and r[0] != 0
        failures += not ok
        print('ok  ' if ok else 'FAIL', name)
        if want is None or not ok:
            print('      core.native:', c[0], c[1][:60], c[2].strip()[:80])
            print('      runner:', r[0], r[1][:60].strip(), r[2].strip()[:100])
    print(len(CASES) - failures, 'of', len(CASES), 'cases agree')
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()
