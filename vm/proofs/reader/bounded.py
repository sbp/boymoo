"""Insert explicit bounds into the last two functions of the translated compiler."""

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


ticks, depth = "ACL2::KRD-TICKS", "ACL2::KRD-DEPTH"
nil = ["COMMON-LISP::QUOTE", "COMMON-LISP::NIL"]


def bound(x, recursive):
    if not isinstance(x, list) or not x or x[0] == "COMMON-LISP::QUOTE":
        return x
    head, *args = x
    args = [bound(arg, recursive) for arg in args]
    if isinstance(head, list):
        op, params, body = head
        if op != "COMMON-LISP::LAMBDA":
            raise ValueError("unexpected operator")
        return [[op, [*params, ticks, depth], bound(body, recursive)], *args, ticks, depth]
    if head == "ACL2::KC-TERM":
        return ["ACL2::KSC-RUN", depth, nil, *args]
    if head == "ACL2::KC-FUNCTIONS":
        n = ["COMMON-LISP::CDR", ticks] if recursive else ticks
        return ["ACL2::KRD-FUNCTIONS", n, depth, *args]
    return [head, *args]


def bounded(line):
    if ticks in line or depth in line:
        raise ValueError("bound variable already occurs")
    tokens = iter(re.findall(r'"(?:\\.|[^"\\])*"|[()]|[^\s()"]+', line))
    tag, name, params, decl, source = parse(tokens, next(tokens))
    if next(tokens, None) or tag != "defun" or decl[0] != "COMMON-LISP::DECLARE":
        raise ValueError("expected a single function")
    recursive = name == "ACL2::KC-FUNCTIONS"
    body = bound(source, recursive)
    if recursive:
        body = ["COMMON-LISP::IF", ["COMMON-LISP::CONSP", ticks], body, nil]
    return write(["defun", name.replace("KC-", "KRD-"), [ticks, depth, *params], body])


for name in ("KC-FUNCTIONS", "KC-MAIN"):
    line, = [line for line in Path(sys.argv[1]).read_text(encoding="latin1").splitlines()
             if line.startswith(f"(defun ACL2::{name} ")]
    print(bounded(line))
