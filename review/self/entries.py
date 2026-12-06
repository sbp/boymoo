"""Associate the prover's entries with the recursive statements in order."""

from itertools import chain
from pathlib import Path
import sys

from prepare import GROUND, definitions, functions, reader


def recursive(group):
    names = {entry[0] for entry in group}
    return any(functions(reader.logical_term(args[-1]), logical=True) & names for args in group)


def obligations(statements):
    for event in statements:
        group = list(definitions([event]))
        if recursive(group):
            yield group[0][0]


def expanded(forms, limit):
    """Expand count selectors so the proof fields can have separate boundaries."""
    for word, data in forms:
        if word != b"c":
            yield word, data
            continue
        grounds, selected = [], False
        for value in data:
            if isinstance(value, int) and value < 0:
                if selected:
                    grounds, selected = [], False
                grounds.append(value)
            else:
                formal, repetitions = (value, 1) if isinstance(value, int) else value
                if not grounds or not isinstance(formal, int) or formal < 1 or not 1 <= repetitions <= limit:
                    raise ValueError("A count group has invalid citations, selectors or repetitions.")
                selected = True
                limit -= repetitions
                for _ in range(repetitions):
                    yield word, [*grounds, formal]
        if not selected:
            raise ValueError("A count group has no selector.")


def groups(proofs, count):
    entry = []
    local = False
    limit = count + sum(word == b"define" for word, _ in proofs)
    for word, data in expanded(proofs, limit):
        entry.append((word, data))
        if word == b"define":
            local = recursive(data[1:])
        elif word in (b"by", b"c", b"skip"):
            if local:
                local = False
            else:
                yield entry
                entry = []
    if entry:
        raise ValueError("The certificate has local entries after its last fixed entry.")


def split(output):
    ground = GROUND.read_bytes()
    texts = [(output / (name + ".statements")).read_bytes() for name in ("library", "checker")]
    packages = reader.packages_of(ground)
    # Each proofs document is written in package ACL2, with bare symbols.
    spelling = reader.bare_test(packages)
    names = [list(obligations(reader.forms(data, packages))) for data in texts]
    proof_forms = reader.forms((output / "combined.proofs").read_bytes(), packages)
    fixed = list(chain.from_iterable(names))
    entries = list(groups(proof_forms, len(fixed)))
    if len(entries) != len(fixed):
        raise ValueError(f"The prover returned {len(entries)} entries for {len(fixed)} recursive statements.")

    first = 0
    for label, statements in zip(("library", "checker"), names):
        last = first + len(statements)
        forms = list(chain.from_iterable(entries[first:last]))
        (output / (label + ".proofs")).write_bytes(reader.IN_ACL2 + reader.canonical(forms, spelling))
        print(f"{label}: {len(statements)} recursive statements")
        first = last


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 -B review/self/entries.py OUTPUT")
    try:
        split(Path(sys.argv[1]))
    except (OSError, ValueError, reader.ReadError) as error:
        sys.exit(str(error))
