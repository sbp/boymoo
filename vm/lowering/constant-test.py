"""From the repository root, prove facts about the records at compiled quotation operands."""

from pathlib import Path
import re
import subprocess as sp


out = Path("build/vm/lowering/constants")
out.mkdir(parents=True, exist_ok=True)
book = Path("vm/lowering")

# Each source uses a separate pool. Repeated quotation operands and
# shared subtrees test both ways of reusing an existing record.
pair = r'("ab" . 7)'
z = "#C(-11/9 -11/9)"
examples = {
    "tree": [f"({pair} {pair})", pair, "NIL", "T"],
    "text": ['""', r'"\"\\;"', r'ACL2::|a\|b|', r"#\;", r"#\)"],
    "numbers": ["-1234567890123456789012345", "-11/9", z, z],
}


def field(s):
    return "" if s == "-" else bytes.fromhex(s).decode("ascii")


def escape(s, delim):
    return delim + s.replace("\\", "\\\\").replace(delim, "\\" + delim) + delim


def part(raw):
    s = field(raw)
    return s if re.fullmatch(r"[-+*/<=>!?$%&_^~.@A-Z0-9]+", s) else escape(s, "|")


def record(row):
    """Express one Kestrel row as a literal or two preceding indices."""
    tag, *args = row
    if tag in {"cons", "frac", "complex"}:
        left, right = map(int, args)
        kind = "T" if tag == "cons" else tag.upper()
        return f"({kind} {left} . {right})"
    if tag == "nil":
        return "(NIL)"
    if tag == "t":
        literal = "T"
    elif tag == "sym":
        literal = "::".join(map(part, args))
    elif tag == "str":
        literal = escape(field(args[0]), '"')
    elif tag == "char":
        literal = "#\\" + chr(int(args[0]))
    elif tag == "int":
        literal = str(int(args[0]))
    else:
        raise ValueError(f"Unknown record {row}")
    return f"(NIL . {literal})"


def compile_quotes(case, values):
    expr = "X"
    for value in reversed(values):
        expr = f"(CONS (QUOTE {value}) {expr})"
    source = f'(in-package "ACL2")\n(defun MAIN (X) (IF {expr} X X))\n'
    core = source.encode("ascii")
    (out / f"{case}.core").write_bytes(core)
    module = sp.check_output(["sh", "vm/compile.sh", "--core"], input=core, timeout=30)
    (out / f"{case}.vm").write_bytes(module)
    rows = iter(line.split() for line in module.decode("ascii").splitlines())
    version, number, count, packages, functions = next(rows)
    if (version, number, packages, functions) != ("kestrel", "1", "0", "1"):
        raise ValueError("Unexpected module header")
    pool = [record(next(rows)) for _ in range(int(count))]
    if next(rows) != ["fn", "1", "2", str(len(values) + 3)]:
        raise ValueError("Unexpected frame")
    # CONS reads the quoted car and the result of its nested cdr.
    indices = []
    for i in range(len(values)):
        op, dst, src, tail = next(rows)
        if (op, dst, tail) != ("cons", "1", "1" if i else "0"):
            raise ValueError("Unexpected instruction")
        indices.append(-1 - int(src))
    suffix = [["brnil", "1", str(len(values) + 2)], ["ret", "0"], ["ret", "0"]]
    if list(rows) != suffix:
        raise ValueError("Unexpected branch after the quotations")
    return list(reversed(indices)), pool


statements = [(book / "pool.statements").read_text()]
proofs = [(book / "pool.structured").read_text()]


def prove(name, formula):
    statements.append(f"(defthm {name}\n  {formula}\n  KEYWORD::RULE-CLASSES NIL)\n")
    proofs.append(f"(proof {name} :by (:eval))\n")


for case, values in examples.items():
    indices, pool = compile_quotes(case, values)
    if len(set(pool)) != len(pool):
        raise ValueError("Repeated records must share one index")
    rows = " ".join(reversed(pool))
    if case == "tree":
        # There are two reserved entries. All further quotation operands
        # in this example already occur in the initial tree or its pool.
        prove("KQ-TREE", f"""(EQUAL (KP-ENCODE (QUOTE {values[0]}) (QUOTE ((NIL . T) (NIL))))
         (QUOTE ({indices[0]} {rows})))""")
        # A row pointing to itself has a forbidden forward reference.
        cycle = " ".join([f"(T 0 . {len(pool) - 1})", *reversed(pool[:-1])])
        prove("KQ-CYCLE", f"(EQUAL (KP-OK (QUOTE ({cycle}))) (QUOTE NIL))")
    name = "KQ-" + case.upper()
    prove(name + "-SAFE", f"(EQUAL (KP-OK (QUOTE ({rows}))) (QUOTE T))")
    for n, (index, literal) in enumerate(zip(indices, values)):
        if not 0 <= index < len(pool):
            raise ValueError("An operand does not select a pool entry")
        prove(f"{name}-READ-{n}",
              f"(EQUAL (KP-GET (QUOTE {index}) (QUOTE ({rows}))) (QUOTE {literal}))")

(out / "quotes.statements").write_text("".join(statements))
(out / "quotes.structured").write_text("".join(proofs))
with (out / "quotes.proofs").open("wb") as stream:
    result = sp.run(["sh", "structured/compile.sh", "--check",
                     "structured/examples/empty.statements",
                     out / "quotes.statements", out / "quotes.structured"],
                    stdout=stream, stderr=sp.PIPE, timeout=60)
(out / "quotes.log").write_bytes(result.stderr)
if result.returncode or b"check: accepted" not in result.stderr.splitlines():
    raise SystemExit(result.stderr.decode("latin1"))
print(sum(map(len, examples.values())), "quotation operands accepted from", len(examples), "modules")
