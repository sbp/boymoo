"""Checks lambdas, mbe, multiple values, packages, attachments and definitions on core.native.

Run from the root of the repository:
    python3 bootstrap/test/features.py CORE RUNNER

CORE runs core.native.  RUNNER is the reference runner of the repository,
build/runner/boymoo-run. Both start with ACL2's initial packages and definitions.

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
    if len(defs) == 1:
        return "(defun " + defs[0][1:]
    return "(mutual-recursion " + " ".join("(cl:defun " + definition[1:] for definition in defs) + ")"


IGNORABLE_INPUT = '(cl:declare (cl:ignorable a:s))'
TRIVIAL_GUARD = '(a:xargs KEYWORD::GUARD cl:t KEYWORD::VERIFY-GUARDS cl:t)'
GUARDED_IDENTITY = f'(cl:declare {TRIVIAL_GUARD})'
GUARDED_CONSTANT = f'(cl:declare (cl:ignorable a:x) {TRIVIAL_GUARD})'
NATURAL_MEASURE = '(cl:declare (a:xargs KEYWORD::MEASURE (a:nfix a:n)))'
INDEPENDENT_GROUP = define('(a:boot-left (a:s) a:s)', '(a:boot-right (a:s) a:s)')


def constrain(name, declarations=''):
    """A native unary signature with an identity witness."""
    return (f'(encapsulate (((a:{name} cl:*) a:=> cl:*)) '
            f'(a:local (cl:defun a:{name} (a:x) {declarations} a:x)))')


def nested(k):
    body = chars("(a:binary-+ (cl:quote 40) a:x)")
    for _ in range(k):
        body = f"((cl:lambda (a:x) {body}) (a:binary-+ a:x (cl:quote 1)))"
    return f"((cl:lambda (a:x) {body}) (cl:quote 0))"


CASES = [
    ('lambda: two formals', [define(f'(a:main (a:s) {IGNORABLE_INPUT} ((cl:lambda (a:x a:y) '
                                    + chars('(a:binary-+ a:x a:y)') + ') (cl:quote 65) (cl:quote 1)))')], 'arg', 'B'),
    ('lambda: a formal of the same name inside', [define(
        f"(a:main (a:s) {IGNORABLE_INPUT} ((cl:lambda (a:x) ((cl:lambda (a:x a:y) " + chars("a:x", "a:y") +
        ") (a:binary-+ a:x (cl:quote 1)) a:x)) (cl:quote 65)))")], 'arg', 'BA'),
    ('lambda: an argument of the caller', [define("(a:main (a:s) ((cl:lambda (a:a) a:a) a:s))")],
     'hello', 'hello'),
    ('lambda: no formals', [define(f'(a:main (a:s) {IGNORABLE_INPUT} ((cl:lambda cl:nil (cl:quote "zero"))))')],
     'arg', 'zero'),
    ('lambda: inside a recursive function', [
        define(f'(a:f (a:n a:acc) {NATURAL_MEASURE} (cl:if (a:zp a:n) a:acc ((cl:lambda (a:m a:acc a:n) '
               '(a:f a:m (cl:cons (cl:code-char (a:binary-+ (cl:quote 64) a:n)) a:acc))) '
               '(a:binary-+ a:n (cl:quote -1)) a:acc a:n)))'),
        define(f'(a:main (a:s) {IGNORABLE_INPUT} (cl:coerce (a:f (cl:quote 5) (cl:quote cl:nil)) (cl:quote cl:string)))')],
     'arg', 'ABCDE'),
    ('lambda: 60 deep', [define(f'(a:main (a:s) {IGNORABLE_INPUT} {nested(60)})')], 'arg', chr(40 + 60)),
    ('lambda: in mutually recursive functions', [
        define(f'(a:boot-even (a:n) {NATURAL_MEASURE} (cl:if (a:zp a:n) (cl:quote cl:t) '
               '((cl:lambda (a:m) (a:boot-odd a:m)) (a:binary-+ a:n (cl:quote -1)))))',
               f'(a:boot-odd (a:n) {NATURAL_MEASURE} (cl:if (a:zp a:n) (cl:quote cl:nil) '
               '((cl:lambda (a:m) (a:boot-even a:m)) (a:binary-+ a:n (cl:quote -1)))))'),
        define(f'(a:main (a:s) {IGNORABLE_INPUT} '
               '(cl:if (a:boot-even (cl:quote 10)) (cl:quote "even") (cl:quote "odd")))')],
     'arg', 'even'),
    ('mbe: the executable half is never run', [
        define(f'(a:boot-exec (a:x) {GUARDED_CONSTANT} (cl:quote "exec"))'),
        define('(a:main (a:s) (a:return-last (cl:quote a:mbe1-raw) (a:boot-exec a:s) a:s))')], 'arg', 'arg'),
    ('mbe: a lambda in the logical half', [define(
        '(a:main (a:s) (a:return-last (cl:quote a:mbe1-raw) (cl:quote "exec") ((cl:lambda (a:x) a:x) a:s)))')],
     'arg', 'arg'),
    ('mbe: inside an mbe', [define(
        '(a:main (a:s) (a:return-last (cl:quote a:mbe1-raw) (cl:quote "e1") '
        '(a:return-last (cl:quote a:mbe1-raw) (cl:quote "e2") a:s)))')], 'arg', 'arg'),
    ('proof context: a local system book', [
        '(local (a:include-book "arithmetic-5/top" KEYWORD::DIR KEYWORD::SYSTEM))',
        define('(a:main (a:s) a:s)')], 'arg', 'arg'),
    ('reclassify an initial function twice', [
        '(verify-termination a:body)', '(verify-termination a:body)',
        define('(a:main (a:s) a:s)')], 'arg', 'arg'),
    ('fieldless object: a redundant declaration and a theorem', [
        '(defstobj a:boot-empty)', '(defstobj a:boot-empty)',
        '(defthm a:boot-empty-recognizes-creation (a:boot-emptyp (a:create-boot-empty)) '
        'KEYWORD::RULE-CLASSES cl:nil)',
        define('(a:main (a:s) a:s)')], 'arg', 'arg'),
    ('mutual recursion: independent definitions with the setting', [
        '(set-bogus-mutual-recursion-ok KEYWORD::WARN)',
        INDEPENDENT_GROUP, '(set-bogus-mutual-recursion-ok cl:nil)',
        define('(a:main (a:s) (a:boot-left (a:boot-right a:s)))')], 'arg', 'arg'),
    ('stop: independent definitions without the setting', [
        INDEPENDENT_GROUP, define('(a:main (a:s) (a:boot-left a:s))')], 'arg', None),
    ('attach: a constrained function', [
        constrain('f'), define(f'(a:g (a:x) {GUARDED_IDENTITY} a:x)'),
        '(defattach a:f a:g)', define('(a:main (a:s) (a:f a:s))')], 'arg', 'arg'),
    ('attach: the native signature guard', [
        '(encapsulate (((a:f cl:*) a:=> cl:* KEYWORD::FORMALS (a:x) KEYWORD::GUARD (cl:stringp a:x))) '
        '(a:local (cl:defun a:f (a:x) a:x)))',
        define('(a:g (a:x) (cl:declare (cl:ignorable a:x) (a:xargs KEYWORD::GUARD (cl:stringp a:x))) '
               '(cl:quote "guarded"))'),
        '(defattach a:f a:g)', define('(a:main (a:s) (a:f a:s))')], 'arg', 'guarded'),
    ('attach: a chain', [
        constrain('f'), constrain('g', GUARDED_IDENTITY),
        define(f'(a:h (a:x) {GUARDED_CONSTANT} (cl:quote "chain"))'),
        '(defattach a:g a:h)', '(defattach a:f a:g)', define('(a:main (a:s) (a:f a:s))')], 'arg', 'chain'),
    ('attach: the later statement is in force', [
        constrain('f'), define(f'(a:g (a:x) {GUARDED_CONSTANT} (cl:quote "g"))'),
        define(f'(a:h (a:x) {GUARDED_CONSTANT} (cl:quote "h"))'),
        '(defattach a:f a:g)', '(defattach a:f a:h)', define('(a:main (a:s) (a:f a:s))')], 'arg', 'h'),
    ('define: an identical definition is redundant', [
        define('(a:h (a:x) a:x)'), define('(a:h (a:x) a:x)'),
        define('(a:main (a:s) (a:h a:s))')], 'arg', 'arg'),
    ('package operations on a non-string', [
        define('(a:main (a:s) (cl:if (a:pkg-imports (cl:quote 0)) (cl:quote "imports") '
               '(cl:if (cl:equal (a:pkg-witness (cl:quote 0)) (cl:quote a:acl2-pkg-witness)) '
               'a:s (cl:quote "witness"))))')], 'arg', 'arg'),
    ('multiple values: result order and quoted MV', [
        define('(a:core-result-chars (a:s) (a:mv (cl:char a:s (cl:quote 0)) '
               '(cl:char a:s (cl:quote 1)) (cl:char a:s (cl:quote 2))))'),
        define('(a:main (a:s) (cl:if (cl:equal (cl:car (cl:quote (a:mv "quoted" "data"))) '
               '(cl:quote a:mv)) (cl:coerce (a:mv-list (cl:quote 3) (a:core-result-chars a:s)) '
               '(cl:quote cl:string)) (cl:quote "bad quotation")))')], 'abc', 'abc'),
    ('multiple values: a tagged list conversion', [
        define('(a:boot-multiple (a:s) (a:mv a:s (cl:cons a:s a:s)))'),
        define('(a:main (a:s) (cl:car ((cl:lambda (a:boymoo-mv-list-data) a:boymoo-mv-list-data) '
               '(a:mv-list (cl:quote 2) (a:boot-multiple a:s)))))')], 'chosen', 'chosen'),
    ('multiple values: bind results and capture outer values', [
        define('(a:boot-bind (a:s a:mv) (a:mv-let (a:first-code a:s a:ignored) '
               '(a:mv (cl:char a:s (cl:quote 0)) (cl:char a:s (cl:quote 1)) (cl:char a:s (cl:quote 2))) '
               '(cl:declare (cl:ignorable a:first-code a:s a:ignored)) '
               '(cl:coerce (cl:cons a:first-code (cl:cons a:s a:mv)) (cl:quote cl:string))))'),
        define('(a:main (a:s) (a:boot-bind a:s (cl:quote (#\\!))))')], 'abc', 'ab!'),
    ('stop: MV has only one result', [define('(a:main (a:s) (a:mv a:s))')], 'arg', None),
    ('stop: a cycle of attachments', [
        constrain('f', GUARDED_IDENTITY), constrain('g', GUARDED_IDENTITY),
        '(defattach a:f a:g)', '(defattach a:g a:f)', define('(a:main (a:s) (a:f a:s))')], 'arg', None),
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
    failures = 0
    for name, lines, arg, want in CASES:
        program = b''.join(expand(line) + b'\n' for line in lines)
        entry = b'(table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE ACL2::MAIN))\n'
        c = run(core, program + entry + arg.encode())
        with tempfile.NamedTemporaryFile(suffix='.program') as f:
            f.write(program)
            f.flush()
            term = b'(ACL2::MAIN (COMMON-LISP::QUOTE "' + arg.encode() + b'"))\n'
            r = run(runner + ['-j', '-w', 'bootstrap/startup-library.lisp', f.name], term, timeout=10)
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
