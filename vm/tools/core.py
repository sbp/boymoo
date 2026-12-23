"""Read ACL2 Core text into Python data, for tests that compare definitions."""

import re

CL, ACL = "COMMON-LISP::", "ACL2::"
NIL = CL + "NIL"

# Keep the canonical spelling of each atom. Latin-1 maps one byte to one
# character, even in a string, a barred symbol part or a character literal.
part = r'\|(?:\\.|[^\\|])*\||[-+*/<=>!?$%&_^~.@a-zA-Z0-9]+'
token = re.compile(r'[()]|;[^\n]*|#\\.|#C\([^)]+\)|"(?:\\.|[^"\\])*"|'
                   rf'({part})(?:::({part}))?|\S', re.S)
# The imports of each package, and the formals and the body of each function.
packages, defs = {}, {}


def unescape(x):
    return re.sub(r'\\(.)', r'\1', x[1:-1], flags=re.S) if x[0] in '"|' else x


def symbol(x):
    return tuple(map(unescape, token.fullmatch(x).groups()))


def spell(s):
    if re.fullmatch(r'[-+*/<=>!?$%&_^~.@A-Z0-9]+', s):
        return s
    return "|" + re.sub(r'([\\|])', r'\\\1', s) + "|"


def elements(x):
    return () if x == NIL else x


def forms(text):
    stack = []
    package = None
    for m in token.finditer(text):
        x = m[0]
        if x == "(":
            stack.append([])
            continue
        if x.startswith(";"):
            continue
        if x == ")":
            x = tuple(stack.pop())
            if not stack:
                head = x[0].removeprefix(ACL)
                if head == "in-package":
                    package = unescape(x[1])
                    prefix = spell(package) + "::"
                else:
                    yield head, x
                continue
        elif m[1] and not m[2] and package and (len(stack) > 1 or stack[0]):
            if x != "." and not re.fullmatch(r'-?\d+(?:/\d+)?', x):
                x = packages[package].get(unescape(x), prefix + x)
        stack[-1].append(x)
    if stack:
        raise ValueError("unfinished form")


def define(x):
    defs[x[1]] = elements(x[2]), x[-1]


def read(text):
    """Add the packages and definitions of TEXT to those that are known."""
    if text.startswith("!"):
        raise ValueError(text)
    for head, x in forms(text):
        if head == "defpkg":
            packages[unescape(x[1])] = {symbol(s)[1]: s for s in elements(x[2][1])}
        elif head in ("defun", "defund"):
            define(x)
        elif head == "mutual-recursion":
            for item in x[1:]:
                define(item)
