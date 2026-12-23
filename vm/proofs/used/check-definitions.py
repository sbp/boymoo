"""Write the definitions of vm/compiler/check.lisp as statements of the proofs.

Usage: check-definitions.py BASE ALL definitions|equations. BASE is the translation of the four
books that the proofs of the compiler use. ALL is the translation of the same
four followed by check.lisp, which must begin with BASE.

A definition is printed as the translator wrote it, except for the setting
that makes it a program, which is left out. Where ACL2 would not guess the
measure of a recursion, a measure takes the place of that setting.

ACL2 cannot admit a definition that runs forever on some argument. WALKS lists
the four that do so at a position such as 1/2, where CHAR gives the first
character for every step. Each is defined by a walk that takes one step for
each unit of a limit, one more than the length of the text. KCW-RHS-NAME is the
translated body, whole, and a theorem states that KC-NAME equals it at every
position that is a natural number. These two are printed by themselves, to
stand after what the proofs of the theorems need.
"""

from pathlib import Path
import re
import sys

PROGRAM = " KEYWORD::MODE KEYWORD::PROGRAM"
DECLARED = "(COMMON-LISP::DECLARE (ACL2::XARGS KEYWORD::RULER-EXTENDERS COMMON-LISP::NIL"
WALKS = ("PLAIN-END", "DIGITS-END", "DOTS-END", "TEXT-FAULT")
MEASURES = {
    "VALUE": "(ACL2::KCF-GAP ACL2::I ACL2::J)",
    "HAS-DIGIT": "(ACL2::KCF-GAP ACL2::I ACL2::J)",
    "EVENTS-FAULT": "(ACL2::KCF-GAP ACL2::POS (COMMON-LISP::LENGTH ACL2::S))",
    "TERM-FAULT": "(ACL2::ACL2-COUNT ACL2::X)",
    "LET-FAULT": "(ACL2::BINARY-+ (COMMON-LISP::QUOTE 1) (ACL2::BINARY-+ (ACL2::ACL2-COUNT ACL2::VALUE) (ACL2::ACL2-COUNT ACL2::BODY)))",
    "TERMS-FAULT": "(ACL2::ACL2-COUNT ACL2::XS)",
    "MBE": "(ACL2::ACL2-COUNT ACL2::X)",
    "ANY-MBE": "(ACL2::ACL2-COUNT ACL2::XS)",
    "DATUM-FAULT": "(ACL2::BINARY-+ (COMMON-LISP::QUOTE 1) (ACL2::BINARY-* (COMMON-LISP::QUOTE 2) (ACL2::ACL2-COUNT ACL2::X)))",
    "DATA-FAULT": "(ACL2::BINARY-* (COMMON-LISP::QUOTE 2) (ACL2::ACL2-COUNT ACL2::XS))",
}
HEAD = re.compile(r"\((?:defun|COMMON-LISP::DEFUN) ACL2::KC-(\S+) \(([^()]*)\) ")


# A token is a character, a string, a name between bars, a parenthesis or a run of others.
TOKEN = re.compile(r'#\\(?:.|\n)|"(?:\\.|[^"\\])*"|\|(?:\\.|[^|\\])*\||[()]|[^\s()"|]+')


def events(text):
    """The events of a translation, each with the places where a definition begins in it."""
    depth, heads = 0, []
    for token in TOKEN.finditer(text):
        if token[0] == "(":
            if not depth:
                start, heads = token.start(), []
            if not depth or depth == 1 and text.startswith("(mutual-recursion ", start):
                heads.append(token.start() - start)
            depth += 1
        elif token[0] == ")":
            depth -= 1
            if not depth:
                yield text[start:token.end()], heads
    if depth:
        raise ValueError("an event is not finished")


def logical(event, heads):
    """EVENT without the program setting of its definitions, which begin at HEADS."""
    pieces, last = [], 0
    for place in heads:
        head = HEAD.match(event, place)
        if head:
            old = DECLARED + PROGRAM
            if not event.startswith(old + "))", head.end()):
                raise ValueError(f"no program setting in {event[place:place + 80]}")
            measure = MEASURES.get(head[1])
            pieces += [event[last:head.end()], DECLARED, f" KEYWORD::MEASURE {measure}" if measure else ""]
            last = head.end() + len(old)
    return "".join(pieces) + event[last:]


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


def limited(x, name):
    """X with the calls of KC-NAME made calls of the walk, one step of the limit further on.

    A LAMBDA around such a call passes the limit on.
    """
    if not isinstance(x, list) or not x or x[0] == "COMMON-LISP::QUOTE":
        return x, False
    head, *rest = x
    pairs = [limited(arg, name) for arg in rest]
    args, found = [arg for arg, _ in pairs], any(f for _, f in pairs)
    if isinstance(head, list):
        op, params, body = head
        body, inside = limited(body, name)
        if op != "COMMON-LISP::LAMBDA":
            raise ValueError("unexpected operator")
        if inside:
            return [[op, [*params, "ACL2::FUEL"], body], *args, "ACL2::FUEL"], True
        return [head, *args], found
    if head == "ACL2::KC-" + name:
        less = ["ACL2::BINARY-+", ["COMMON-LISP::QUOTE", "-1"], "ACL2::FUEL"]
        return ["ACL2::KCW-" + name, less, *args], True
    return [head, *args], found


def walk(event):
    """A limited walk, the function, and its equation, for a definition of WALKS."""
    head = HEAD.match(event)
    name, formals = head[1], head[2]
    declaration = re.compile(r"\(COMMON-LISP::DECLARE \(ACL2::XARGS KEYWORD::RULER-EXTENDERS COMMON-LISP::NIL"
                             + PROGRAM + r"\)\) ").match(event, head.end())
    body = event[declaration.end():-1]
    call = f"(ACL2::KC-{name} "
    if call not in body or "ACL2::FUEL" in body:
        raise ValueError(f"unexpected body of KC-{name}")
    # Beyond the limit a walk ends as at the end of the text.
    last = ("(COMMON-LISP::IF (ACL2::ZP ACL2::DEPTH) (COMMON-LISP::QUOTE COMMON-LISP::NIL) "
            '(ACL2::KC-AT (COMMON-LISP::QUOTE "an event is not finished") ACL2::S ACL2::START))'
            if name == "TEXT-FAULT" else "ACL2::I")
    tokens = iter(TOKEN.findall(body))
    inner = write(limited(parse(tokens, next(tokens)), name)[0])
    yield (f"(defun ACL2::KCW-{name} (ACL2::FUEL {formals}) "
           "(COMMON-LISP::DECLARE (ACL2::XARGS KEYWORD::RULER-EXTENDERS COMMON-LISP::NIL)) "
           f"(COMMON-LISP::IF (ACL2::ZP ACL2::FUEL) {last} {inner}))")
    yield f"(defun ACL2::KC-{name} ({formals}) (ACL2::KCW-{name} (ACL2::KC-BUDGET ACL2::S) {formals}))"
    yield f"(defun ACL2::KCW-RHS-{name} ({formals}) {body})"
    yield (f"(defthm ACL2::KC-{name}-EQUATION (ACL2::IMPLIES (ACL2::NATP ACL2::I) "
           f"(COMMON-LISP::EQUAL (ACL2::KC-{name} {formals}) (ACL2::KCW-RHS-{name} {formals}))) "
           "KEYWORD::RULE-CLASSES COMMON-LISP::NIL)")


base, every = (Path(name).read_bytes().decode("latin1") for name in sys.argv[1:3])
if not every.startswith(base):
    raise SystemExit("The compiler's four books translate to another text here than in the proofs.")
equations = {"definitions": False, "equations": True}[sys.argv[3]]
out = sys.stdout
out.reconfigure(encoding="latin1")
print('(in-package "ACL2")\n')
print("; Generated from the translation of vm/compiler/check.lisp.")
for event, heads in events(every[len(base):]):
    head = HEAD.match(event)
    if head and head[1] in WALKS:
        for piece in walk(event):
            if piece.startswith(("(defthm ", "(defun ACL2::KCW-RHS-")) == equations:
                print(piece)
    elif not head and not event.startswith("(mutual-recursion "):
        raise SystemExit(f"unexpected event {event[:80]}")
    elif not equations:
        print(logical(event, heads))
