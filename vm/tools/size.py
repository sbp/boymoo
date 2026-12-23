"""Prints the canonical size in bytes of Lisp source files: comments
removed (; to the end of the line, and #| |# blocks, which nest), and each
run of whitespace outside strings and |symbols| made one space. What a
file says to ACL2 alone is not counted (see acl2_only). The last line is
the total. Usage: python3 size.py FILE..."""
import re
import sys

TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|\|(?:[^|\\]|\\.)*\||#\\.|[()]| |[^\s()"|]+', re.S)
SETTINGS = ("SET-IGNORE-OK", "SET-IRRELEVANT-FORMALS-OK")
DATA = "BOYMOO-MV-LIST-DATA"


def acl2_only(tokens):
    """Mark the tokens that change only what ACL2 does with a file.

    These are a setting at top level that allows unused variables, a
    declaration of a definition that gives its measure and nothing else,
    and the call that makes a list of several results. The checker reads
    the same statements without them (spec/formats.md, section 4).
    """
    drop, stack = set(), []
    solid = [i for i, token in enumerate(tokens) if token != " "]
    names = [tokens[i].upper().replace("ACL2::", "").replace("COMMON-LISP::", "") for i in solid]
    for at, name in enumerate(names):
        if name == "(":
            quoted = at > 0 and names[at - 1].endswith(("'", "`")) or names[at + 1:at + 2] == ["QUOTE"]
            stack.append((at, len(stack), quoted or bool(stack) and stack[-1][2]))
        elif name == ")" and stack:
            start, depth, quoted = stack.pop()
            form = names[start:at + 1]
            if len(form) < 3 or quoted:
                continue
            whole = (depth == 0 and form[1] in SETTINGS
                     or depth == 1 and form[1:5] == ["DECLARE", "(", "XARGS", "KEYWORD::MEASURE"]
                     and not any(word.startswith("KEYWORD::") for word in form[5:]))
            if whole:
                # The space after the form goes with it.
                drop.update(range(solid[start], solid[at] + 2))
            elif (form[1:8] == ["(", "LAMBDA", "(", DATA, ")", DATA, ")"]
                  and form[8:12] == ["(", "MV-LIST", "(", "QUOTE"] and form[13] == ")"
                  and form[-2:] == [")", ")"] and len(form) > 16):
                inner = start + 14
                drop.update(range(solid[start], solid[inner]))
                drop.update(range(solid[at - 1], solid[at] + 1))
    return drop


def canonical(text):
    out = []
    i, n = 0, len(text)
    space = False
    while i < n:
        c = text[i]
        if c == '"' or c == '|':
            j = i + 1
            while j < n and text[j] != c:
                j += 2 if text[j] == '\\' else 1
            if space and out:
                out.append(' ')
            space = False
            out.append(text[i:j + 1])
            i = j + 1
        elif c == ';':
            while i < n and text[i] != '\n':
                i += 1
        elif text.startswith('#|', i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith('#|', i):
                    depth, i = depth + 1, i + 2
                elif text.startswith('|#', i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            space = True
        elif text.startswith('#\\', i):
            if space and out:
                out.append(' ')
            space = False
            out.append(text[i:i + 3])
            i += 3
        elif c.isspace():
            space = True
            i += 1
        else:
            if space and out:
                out.append(' ')
            space = False
            out.append(c)
            i += 1
    tokens = TOKEN.findall(''.join(out))
    drop = acl2_only(tokens)
    return ''.join(token for i, token in enumerate(tokens) if i not in drop)


total = 0
for name in sys.argv[1:]:
    with open(name, encoding='utf-8', errors='surrogateescape') as f:
        size = len(canonical(f.read()).encode('utf-8', 'surrogateescape'))
    total += size
    print(f'{size:>10}  {name}')
print(f'{total:>10}  total')
