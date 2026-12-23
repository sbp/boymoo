"""Extract the recursive right sides and the complete entry of the Light compiler."""

from pathlib import Path
import re
import sys


def parse(tokens, token):
    if token != "(":
        return token
    children = []
    for token in tokens:
        if token == ")":
            return children
        children.append(parse(tokens, token))
    raise ValueError("unclosed form")


def write(x):
    return "(" + " ".join(map(write, x)) + ")" if isinstance(x, list) else x


def extract(line):
    tokens = iter(re.findall(r'"(?:\\.|[^"\\])*"|[()]|[^\s()"]+', line))
    form = parse(tokens, next(tokens))
    if next(tokens, None):
        raise ValueError("expected one top-level event per line")
    return form


def definition(form, expected):
    tag, name, args, declaration, body = form
    if (tag not in ("defun", "COMMON-LISP::DEFUN") or name != "ACL2::KC-" + expected
            or declaration[0] != "COMMON-LISP::DECLARE"):
        raise ValueError("unexpected compiler definition")
    if expected != "MAIN":
        name = "ACL2::KRU-RHS-" + expected
    return write(["defun", name, args, body])


lines = Path(sys.argv[1]).read_text(encoding="latin1").splitlines()
mutual, = [extract(line) for line in lines
           if line.startswith("(mutual-recursion (COMMON-LISP::DEFUN ACL2::KC-TERM ")]
_, term, arguments = mutual
print(definition(term, "TERM"))
print(definition(arguments, "ARGS"))
for name in ("FUNCTIONS", "MAIN"):
    form, = [extract(line) for line in lines if line.startswith("(defun ACL2::KC-" + name + " ")]
    print(definition(form, name))
