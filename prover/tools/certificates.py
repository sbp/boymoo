"""Locate the main obligations and their skips in certificates from the prover."""

from collections import namedtuple
from pathlib import Path
import re
import sys

sys.path.insert(0, "checks")
import reader


# The writer emits explicit symbol packages and separates its entries with
# line feeds. Strings, barred symbol parts and characters can hold parentheses.
TOKENS = re.compile(rb'"[^"\\]*(?:\\.[^"\\]*)*"|\|[^|\\]*(?:\\.[^|\\]*)*\||#\\.|;[^\n]*|[()]', re.S)
HEAD = re.compile(rb"\(([a-z]+)(?=[ )])")
QUOTE = reader.symbol(reader.CL, b"QUOTE")
MBE = [QUOTE, reader.symbol(reader.ACL2, b"MBE1-RAW")]
RETURN_LAST = reader.symbol(reader.ACL2, b"RETURN-LAST")


Group = namedtuple("Group", "begin end last_form skipped")


def forms(data):
    depth = 0
    for token in TOKENS.finditer(data):
        kind = data[token.start()]
        if kind == 40:
            if depth == 0:
                start = token.start()
            depth += 1
        elif kind == 41:
            depth -= 1
            if depth < 0:
                raise ValueError("closing parenthesis outside a certificate form")
            if depth == 0:
                head = HEAD.match(data, start)
                if head is None:
                    raise ValueError("certificate form has no entry name")
                yield start, token.end(), head[1]
    if depth:
        raise ValueError("incomplete certificate form")


def recursive(definitions):
    names = {definition[0] for definition in definitions}
    terms = [definition[2] for definition in definitions]
    while terms:
        term = terms.pop()
        if not isinstance(term, list) or not term or term[0] == QUOTE:
            continue
        operator = term[0]
        if reader.symbolp(operator) and operator in names:
            return True
        if operator == RETURN_LAST and len(term) == 4 and term[1] == MBE:
            terms.append(term[3])
        else:
            if isinstance(operator, list):
                terms.append(operator[2])
            terms.extend(term[1:])
    return False


def groups(data, package_sources):
    begin, first = 0, 1
    local_pending = False
    number = 0
    packages = None
    for number, (start, end, head) in enumerate(forms(data), 1):
        if local_pending and head not in (b"by", b"skip"):
            raise ValueError("recursive local definition has no certificate")
        if head == b"define":
            if packages is None:
                packages = reader.packages_of(*(source.read_bytes() for source in package_sources))
            cursor = reader.Text(data, packages)
            cursor.i = start
            _, args = cursor.form()
            local_pending = recursive(args[1:])
        elif head in (b"by", b"skip"):
            if local_pending:
                local_pending = False
            else:
                yield Group(begin, end, number, head == b"skip")
                begin, first = end, number + 1
        elif head not in (b"choose", b"lemma"):
            raise ValueError("unexpected prover certificate form {!r}".format(head))
    if first <= number:
        raise ValueError("certificate ends before the main obligation")


def main():
    if len(sys.argv) < 3:
        sys.exit("Usage: python3 -B prover/tools/certificates.py CERTIFICATE CONTEXT [CONTEXT ...]")
    certificate, *sources = (Path(name) for name in sys.argv[1:])
    try:
        for position, group in enumerate(groups(certificate.read_bytes(), sources), 1):
            if group.skipped:
                print(position, group.last_form)
    except (ValueError, reader.Bad) as error:
        sys.exit("{}: {}".format(certificate, error))


if __name__ == "__main__":
    main()
