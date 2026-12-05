"""Write the checker statements, their startup dependencies and the prover aids."""

from pathlib import Path
import subprocess
import sys

sys.path.insert(0, "checks")
import reader

sys.path.insert(0, "review")
from verify import checker_sources

GROUND = Path("spec/ground.txt")
DECLARE = reader.symbol(reader.CL, b"DECLARE")
XARGS = reader.symbol(reader.ACL2, b"XARGS")
MEASURE = reader.keyword(b"MEASURE")
RELATION = reader.keyword(b"WELL-FOUNDED-RELATION")
ORDINAL_LESS = reader.symbol(reader.ACL2, b"O<")
RETURN_LAST = reader.symbol(reader.ACL2, b"RETURN-LAST")
MBE = reader.symbol(reader.ACL2, b"MBE1-RAW")
ACL2_HINTS = {reader.keyword(name) for name in (b"HINTS", b"GUARD-HINTS")}


def definitions(forms):
    for word, args in forms:
        if word == b"defun":
            yield args
        elif word == b"mutual-recursion":
            yield from (member[1:] for member in args)


def functions(term, *, logical=False):
    todo, names = [term], set()
    while todo:
        term = todo.pop()
        if not isinstance(term, list) or term[0] == reader.QUOTE:
            continue
        head, *arguments = term
        if isinstance(head, list):
            todo.append(head[2])
        else:
            names.add(head)
        if logical and head == RETURN_LAST and len(arguments) == 3 and reader.unquote(arguments[0]) == MBE:
            todo.append(arguments[2])
        else:
            todo.extend(arguments)
    return names


def measures(forms):
    for name, _, *body in definitions(forms):
        options = {}
        for declaration in body[:-1]:
            if declaration[0] == DECLARE:
                for setting in declaration[1:]:
                    if setting[0] == XARGS:
                        options.update(zip(setting[1::2], setting[2::2]))
        if MEASURE in options:
            yield b"measure", [name, options[MEASURE], options.get(RELATION, ORDINAL_LESS),
                               ("str", b"declared")]


def statement_definition(args):
    name, formals, *declarations, body = args
    result = []
    for declaration in declarations:
        clauses = []
        for setting in declaration[1:]:
            if setting[0] != XARGS:
                clauses.append(setting)
                continue
            arguments = [value for key, term in zip(setting[1::2], setting[2::2])
                         if key not in ACL2_HINTS for value in (key, term)]
            if arguments:
                clauses.append([XARGS, *arguments])
        if clauses:
            result.append([DECLARE, *clauses])
    return [name, formals, *result, body]


def statement(event):
    word, args = event
    if word == b"defun":
        return word, statement_definition(args)
    if word == b"mutual-recursion":
        return word, [[member[0], *statement_definition(member[1:])] for member in args]
    return event


def select_library(ground, library, source):
    known = {args[0] for args in definitions(ground)}
    known.update(args[0] for word, args in reader.ground_records(ground) if word == b"primitive")
    known.update(args[0] for args in definitions(source))
    providers = {args[0]: index for index, event in enumerate(library)
                 for args in definitions([event])}
    needed = set()
    todo = functions_in(source)
    while todo:
        name = todo.pop()
        if name in known:
            continue
        index = providers.get(name)
        if index is None:
            raise ValueError(f"Startup has no definition of {reader.write(name).decode('latin-1')}.")
        event = library[index]
        needed.add(index)
        known.update(args[0] for args in definitions([event]))
        todo.update(functions_in([event]))
    return [event for index, event in enumerate(library) if index in needed]


def functions_in(forms):
    names = set().union(*(functions(args[1]) for _, args in measures(forms)))
    for args in definitions(forms):
        names.update(functions(reader.logical_term(args[-1])))
    return names


def main(output, library_path):
    output.mkdir(parents=True, exist_ok=True)
    ground_data = GROUND.read_bytes()
    ground = reader.forms(ground_data)
    source_data = b"\n".join(path.read_bytes() for path in checker_sources())
    source = reader.forms(source_data, reader.packages_of(ground_data))
    library = reader.forms(library_path.read_bytes(), reader.packages_of(ground_data))
    selected = select_library(ground, library, source)
    statements = [statement(event) for event in source if event[0] != b"local"]
    aids = list(measures(statements))
    (output / "checker.statements").write_bytes(reader.canonical(statements))
    (output / "checker.aids").write_bytes(reader.canonical(aids))
    (output / "library.statements").write_bytes(reader.canonical(list(map(statement, selected))))
    (output / "library.aids").write_bytes(reader.canonical(list(measures(selected))))
    print(f"Checker statements: {len(statements)}\nStartup definitions: {len(selected)}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("Usage: python3 -B review/self/prepare.py OUTPUT STARTUP-STATEMENTS")
    try:
        main(Path(sys.argv[1]), Path(sys.argv[2]))
    except (OSError, ValueError, subprocess.SubprocessError, reader.ReadError) as error:
        sys.exit(str(error))
