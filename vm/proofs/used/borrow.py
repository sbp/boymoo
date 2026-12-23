"""Print structured proofs with the local lemmas of the accepted book that they cite.

Usage: borrow.py BOOK PREFIX FILE... > SOURCE

BOOK is the structured text of the accepted book. Its lemmas are local to it,
so a later text cannot cite them, and may not use their names again. Each one
that the FILEs cite, as NAME or as PREFIX-NAME, is copied from BOOK with all
that it uses under the name PREFIX-NAME, and the citations follow. What the
FILEs define themselves stays theirs.
"""

from pathlib import Path
import re
import sys

LOCAL = re.compile(r"\((?:lemma|define) ([^\s()]+)")
WORD = re.compile(r'"(?:\\.|[^"\\])*"|;[^\n]*|[^\s()"\';]+')


def forms(text):
    """The top-level forms of a structured text, which has no character constants."""
    start, depth = None, 0
    for token in re.finditer(r'"(?:\\.|[^"\\])*"|;[^\n]*|[()]', text):
        if token[0] == "(":
            if not depth:
                start = token.start()
            depth += 1
        elif token[0] == ")":
            depth -= 1
            if not depth:
                yield text[start:token.end()]


def words(text):
    return {word.lower() for word in WORD.findall(text) if word[0] not in '";'}


def main():
    book, prefix, files = sys.argv[1], sys.argv[2].lower() + "-", sys.argv[3:]
    local = {}
    for form in forms(Path(book).read_text(encoding="latin1")):
        head = LOCAL.match(form)
        if head:
            local[head[1].lower()] = form
    source = "".join(Path(name).read_text(encoding="latin1") for name in files)
    own = {head[1].lower() for head in map(LOCAL.match, forms(source)) if head}
    cited = words(source)
    wanted = {name for name in local if name not in own and name in cited
              or prefix + name not in own and prefix + name in cited}
    used, waiting = set(), sorted(wanted)
    while waiting:
        name = waiting.pop()
        if name not in used:
            used.add(name)
            waiting += [word for word in words(local[name]) if word in local and word != name]

    def rename(text, names):
        return WORD.sub(lambda word: prefix + word[0].lower() if word[0].lower() in names else word[0], text)

    clash = own & {prefix + name for name in used}
    if clash:
        raise SystemExit(f"{sorted(clash)} are defined here and copied too")
    sys.stdout.reconfigure(encoding="latin1")
    print('(in-package "ACL2")\n')
    for name, form in local.items():
        if name in used:
            print(rename(form, used) + "\n")
    print(rename(source, wanted))


main()
