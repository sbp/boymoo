"""Count source bytes for Kestrel's non-Lisp files.

Use Python's tokenizer for Python strings and comments. The C and C++
sources here use ordinary string and character literals. Gamma uses
double-quoted strings. Shell comments occupy whole lines. Retain all
string contents. For Markdown normalize whitespace alone. Use size.py
for the Lisp sources.
"""

import io
from pathlib import Path
import re
import sys
import tokenize


def python_spans(source):
    offsets = [0]
    for line in source.splitlines(keepends=True):
        offsets.append(offsets[-1] + len(line))
    for token in tokenize.generate_tokens(io.StringIO(source).readline):
        if token.type in (tokenize.STRING, tokenize.COMMENT):
            (row, col), (end, last) = token.start, token.end
            yield offsets[row-1] + col, offsets[end-1] + last, token.type == tokenize.STRING


def spans(source, suffix):
    if suffix == ".py":
        yield from python_spans(source)
    elif suffix == ".gamma":
        for match in re.finditer(r'("[^"]*")|#[^\n]*', source):
            yield match.start(), match.end(), bool(match[1])
    elif suffix in (".c", ".cpp", ".h", ".sh"):
        comment = r"^[ \t]*#[^\n]*" if suffix == ".sh" else r"//[^\n]*|/\*.*?\*/"
        pattern = r"""("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')|""" + comment
        for match in re.finditer(pattern, source, re.S | re.M):
            yield match.start(), match.end(), bool(match[1])
    elif suffix != ".md":
        raise ValueError(f"unknown source type {suffix}")


def canonical(source, suffix):
    parts = []
    pos = 0
    for first, last, literal in spans(source, suffix):
        if literal:
            parts.extend((re.sub(r"\s+", " ", source[pos:first]), source[first:last]))
            pos = last
        else:
            source = source[:first] + " " * (last - first) + source[last:]
    parts.append(re.sub(r"\s+", " ", source[pos:]))
    return "".join(parts).strip()


total = 0
for name in sys.argv[1:]:
    path = Path(name)
    size = len(canonical(path.read_text(encoding="utf-8"), path.suffix).encode("utf-8"))
    total += size
    print(f"{size:>10}  {name}")
print(f"{total:>10}  total")
