"""Write the checker's proof entries in the order of its statements."""

import sys

from descent import (
    Hypotheses, direct_builtin, gap_decrease, measure_ordinal, run_decrease,
    selector_decrease, walk_decrease,
)
from lexer import LexerProofs
from library import COUNT, GAP, LEN, Library, plus
from proof import ONE, freeze, proof_entry, quote, read_forms, read_lines, reader, thaw, unique, write
from termination import logical_body, obligation_cases, obligations, recursive_calls, selector_plan


DECREMENTS = {
    b"NTH-ELEM": 0, b"REPLACE-NTH": 0, b"BUMP": 0, b"MV-NTH-TERMS": 1,
    b"STRING-CHARS": 2, b"STRING-FORMS": 3, b"CHOICE-FRESH-VARIABLE": 3,
    b"CORE-MV-VARIABLE": 1,
}
INCREMENTS = {b"DIGIT-COUNT": (2, 9)}


def measures_for(definitions, calls):
    name, formals, _ = definitions[0]
    label = name[2]
    if label in DECREMENTS:
        return {name: (COUNT, formals[DECREMENTS[label]])}
    if label in INCREMENTS:
        index, bound = INCREMENTS[label]
        return {name: (GAP, quote(bound), formals[index])}
    if label == b"TENS-UP-TO":
        return {name: (GAP, plus(ONE, formals[0]), formals[1])}
    if label == b"RUN":
        return {name: plus((LEN, formals[0]), (LEN, formals[3]))}
    if label == b"WALK":
        return {fn: plus(ONE, (COUNT, args[0])) if fn[2].startswith(b"WALK")
                else (COUNT, args[0]) for fn, args, _ in definitions}
    if label in (b"PARSE-LOOP", b"LOAD-GROUND"):
        return {name: (LEN, formals[0])}
    selectors = selector_plan(definitions, calls)
    if not selectors:
        raise ValueError("No measure for " + text(name))
    return {fn: (COUNT, arg) for fn, arg in selectors.items()}


def prove_definition(lib, definitions, measures, calls, lexer=None):
    name = definitions[0][0]
    proofs, proved = [], set()
    for clause, call in obligation_cases(definitions, measures, calls):
        if clause in proved:
            continue
        proved.add(clause)
        if not call:
            proof = measure_ordinal(lib, clause[0][1])
        else:
            tests = Hypotheses(lib, call.tests)
            proof = direct_builtin(lib, clause, tests)
            if proof is None:
                goal = clause[-1]
                if goal[2][0] == GAP:
                    proof = gap_decrease(lib, goal, tests)
                elif name[2] == b"RUN":
                    proof = run_decrease(lib, goal, tests, lexer.relation)
                elif name[2] == b"WALK":
                    proof = walk_decrease(lib, goal, tests)
                elif lexer:
                    proof = lexer.decrease(goal, tests)
                else:
                    proof = selector_decrease(lib, goal, tests)
        proofs.append(lib.subsume(proof, clause))
    fields = (name,) + tuple(measures[fn] for fn, _, _ in definitions)
    return proof_entry("measure", name, fields, proofs)


def logical_definition(form, definitions):
    word, fields = form
    bodies = [thaw(body) for _, _, body in definitions]
    if word == b"defun":
        fields = fields[:-1] + bodies
    elif word == b"mutual-recursion":
        fields = [definition[:-1] + [body] for definition, body in zip(fields, bodies)]
    else:
        raise ValueError("A definition requires a native definition event")
    return reader.canonical([(word, fields)])


def generate(statements, baseline, directory, logical):
    lib = Library()
    lib.build()
    entries = list(lib.entries)
    recursive, changed, logical_lines = [], [], []
    seen = {}
    lexer = None
    forms, packages = read_forms(statements)
    for form in forms:
        raw = reader.canonical([form])
        word, data = reader.semantic(form, packages)
        if word != b"define":
            logical_lines.append(raw)
            continue
        if raw in seen:
            logical_lines.append(seen[raw])
            continue
        rulers, *definitions = freeze(data)
        stripped = tuple((fn, args, logical_body(body)) for fn, args, body in definitions)
        changed_names = tuple(old[0] for old, new in zip(definitions, stripped) if old != new)
        seen[raw] = logical_definition(form, stripped) if changed_names else raw
        logical_lines.append(seen[raw])

        calls = tuple(recursive_calls(rulers, definitions))
        if not calls:
            for definition in stripped if logical else definitions:
                lib.add_definition(*definition)
            if changed_names:
                changed.append((changed_names, 0, 0, 0))
            continue
        name = definitions[0][0]
        recursive.append(name)
        measures = measures_for(definitions, calls)
        if changed_names:
            plain_calls = tuple(recursive_calls(rulers, stripped))
            raw_clauses = obligations(definitions, measures, calls)
            plain_clauses = obligations(stripped, measures, plain_calls)
            normalized = unique(tuple(map(logical_body, clause)) for clause in raw_clauses)
            if normalized != plain_clauses:
                raise ValueError("Different logical obligations for " + text(name))
            differences = sum(a != b for a, b in zip(raw_clauses, plain_clauses))
            differences += abs(len(raw_clauses) - len(plain_clauses))
            changed.append((changed_names, len(raw_clauses), len(plain_clauses), differences))
        accepted_definitions = stripped if logical else definitions
        if logical:
            calls = tuple(recursive_calls(rulers, stripped))
        first_lemma = len(lib.entries)
        if name[2] == b"PARSE-LOOP":
            lexer = LexerProofs(lib)
            lexer.build()
        elif name[2] == b"LOAD-GROUND":
            lexer.build_forms()
        entries.extend(lib.entries[first_lemma:])
        uses_lexer = name[2] in (b"PARSE-LOOP", b"LOAD-GROUND", b"RUN")
        entries.append(prove_definition(lib, accepted_definitions, measures, calls,
                                        lexer if uses_lexer else None))
        for definition in accepted_definitions:
            lib.add_definition(*definition)

    baseline_names = tuple(data[0] for _, word, data in read_lines(baseline, statements)
                           if word == "skip")
    if tuple(recursive) != baseline_names:
        raise ValueError("The recursive statements differ from the all-skip entries")
    if logical:
        with open(directory + "/logical.statements", "wb") as out:
            out.writelines(logical_lines)
    stem = "logical" if logical else "checker"
    with open(directory + "/" + stem + ".proofs", "wb") as out:
        for _, _, _, source in entries:
            out.write(source)
    if not logical:
        with open(directory + "/sizes.tsv", "w") as out:
            print("entry\tname\tproofs\tsteps per proof\tsteps\tentry bytes", file=out)
            for kind, name, counts, source in entries:
                print(kind, text(name), len(counts), ",".join(map(str, counts)), sum(counts),
                      len(source), sep="\t", file=out)
        with open(directory + "/mbe.tsv", "w") as out:
            print("functions with mbe\tobligations\tlogical obligations\tchanged clauses",
                  file=out)
            for names, raw_count, plain_count, differences in changed:
                print(",".join(map(text, names)), raw_count, plain_count, differences,
                      sep="\t", file=out)


def text(datum):
    return write(datum).decode("latin-1")


if __name__ == "__main__":
    if len(sys.argv) == 4:
        generate(*sys.argv[1:], logical=False)
    elif len(sys.argv) == 5 and sys.argv[4] == "logical":
        generate(*sys.argv[1:4], logical=True)
    else:
        sys.exit("Usage: python3 -B review/self/pilot.py STATEMENTS ALL-SKIPS DIRECTORY [logical]")
