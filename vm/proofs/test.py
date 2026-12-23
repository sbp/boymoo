"""Check actual compiler fragments against the proved expression model.

Run from the repository root.
The adapter decodes only the vocabulary exercised here. It never uses
the compiler to read the result or to choose the expected instruction
sequence. The generated theorems quantify over registers and tables.
"""

from pathlib import Path
import runpy
import subprocess as sp


out = Path("build/vm/proof-tests")
out.mkdir(parents=True, exist_ok=True)
books = ("expressions", "registers", "placement", "branches")
ops = {"car": "CAR", "cons": "CONS", "cdr": "CDR", "equal": "EQUAL",
       "stringp": "STRINGP", "length": "LENGTH", "add": "BINARY-+",
       "subseq": "SUBSEQ", "consp": "CONSP", "nth": "NTH"}
examples = [
    "X",
    ("CAR", ("CONS", "X", "X")),
    ("SUBSEQ", "X", ("BINARY-+", "0", "1"), ("LENGTH", "X")),
    ("NTH", "0", ("CONS", ("CAR", ("CONS", "X", "X")), "NIL")),
    ("IF", ("EQUAL", "X", '""'), "X", '"a"'),
    ("IF", "X", ("IF", "X", "X", '"left"'), '"right"'),
    ("IF", ("STRINGP", "X"), ("CAR", ("CONS", "X", '"unused"')),
     ("IF", ("CONSP", "X"), ("CDR", "X"), '"atom"')),
    ("IF", ("IF", ("STRINGP", "X"), ("EQUAL", "X", '""'), "NIL"),
     ("SUBSEQ", "X", "0", ("LENGTH", "X")),
     ("IF", ("EQUAL", "X", '"a"'), '"b"', "X")),
    ("CONS", ("IF", "X", "X", "NIL"), ("IF", "X", "T", "X")),
    ("SUBSEQ", ("IF", "X", "X", '"q"'), "0", ("IF", "X", ("LENGTH", "X"), "1")),
    ("CAR", ("CONS", "X", ("IF", "X", "X", '"unused"'))),
    ("IF", ("CONSP", ("IF", "X", "X", "NIL")),
     ("CAR", ("IF", "X", "X", "NIL")), "NIL"),
]


def render(term, core=False):
    if isinstance(term, str):
        return f"(QUOTE {term})" if core and term != "X" else term
    op, *args = term
    return "(" + op + " " + " ".join(render(a, core) for a in args) + ")"


def height(term):
    if isinstance(term, str):
        return 0
    children = list(map(height, term[1:]))
    if term[0] == "IF":
        return 1 + max(children)
    # A conditional in argument i requires a descent into the argument
    # list, a step past each earlier argument and a descent into i.
    return max((i + 2 + h for i, h in enumerate(children) if h), default=0)


def require(condition):
    if not condition:
        raise ValueError("Fragment disagrees with the model's input conventions")


def compare_source():
    """Compare function bodies and formals after translation to Core."""
    reader = runpy.run_path("vm/tools/core.py")
    reader["read"](Path("spec/ground.txt").read_bytes().decode("latin1"))
    source = b"\n".join(Path(f"vm/compiler/{name}.lisp").read_bytes()
                        for name in ("reader", "data", "lower", "module"))
    core = sp.check_output(["build/light-to-native/light-to-core.native"],
                           input=source, timeout=30)
    names = {"ACL2::KC-BIND", "ACL2::KC-VALUES", "ACL2::KC-MOVE", "ACL2::KC-RETURN",
             "ACL2::KC-PRIMITIVE", "ACL2::KC-FORMALS", "COMMON-LISP::ACONS"}

    def startup_names(term):
        if isinstance(term, tuple):
            return tuple(map(startup_names, term))
        return "COMMON-LISP::ACONS" if term == "ACL2::KF-ACONS" else term

    def definitions(data, rename=False):
        result = {}
        for head, f in reader["forms"](data.decode("latin1")):
            if head != "defun":
                continue
            name, value = f[1], (f[2], f[-1])
            if rename:
                name, value = startup_names((name, value))
            if name in names:
                result[name] = value
        return result

    book = {}
    for path in ("proofs/source", "lowering/delivery", "transfers/predicate", "lowering/formals"):
        data = Path(f"vm/{path}.statements").read_bytes()
        book.update(definitions(data, rename=path == "lowering/formals"))
    program = definitions(core)
    program.update(definitions(Path("bootstrap/startup-library.lisp").read_bytes()))
    if book.keys() != names or book != program:
        raise ValueError("Compiler definitions disagree with the proof books")
    print(len(names), "compiler and startup definitions matched")


def unary(n):
    require(n >= 0)
    return "(" + " ".join(["NIL"] * n) + ")" if n else "NIL"


def quote(data):
    return f"(QUOTE {data})"


def chain(*fields, tail="(QUOTE NIL)"):
    for field in reversed(fields):
        tail = f"(CONS {field} {tail})"
    return tail


def decode(module):
    rows = iter(row.split() for row in module.decode("ascii").splitlines())
    version, one, nc, np, nf = next(rows)
    require((version, one, np, nf) == ("kestrel", "1", "0", "1"))
    require(next(rows) == ["nil"] and next(rows) == ["t"])
    pool = ["NIL", "T"]
    for _ in range(2, int(nc)):
        tag, value = next(rows)
        if tag == "str":
            literal = "" if value == "-" else bytes.fromhex(value).decode("ascii")
            require(literal.isalpha() or not literal)
            pool.append('"' + literal + '"')
        else:
            require(tag == "int")
            pool.append(str(int(value)))
    fn, arity, width, count = next(rows)
    require(fn == "fn" and arity == "1")
    code = list(rows)
    require(len(code) == int(count))
    # The outer call forces value position. It consumes the fragment's
    # returned operand, and CAR then returns the original value.
    require(code[-3][:2] == ["cons", "1"] and code[-3][3:] == ["-1"])
    require(code[-2:] == [["car", "1", "1"], ["ret", "1"]])
    result = int(code[-3][2])
    peak = 1

    def operand(k):
        require(k < int(width))
        if k <= 0:
            return chain(quote("NIL"), tail=quote("X" if k == 0 else pool[-1-k]))
        return chain(quote("T"), tail=quote(unary(k)))

    decoded = []
    for pc, (op, *args) in enumerate(code[:-3]):
        d, *rest = map(int, args)
        if op in ("jmp", "brnil"):
            target = d if op == "jmp" else rest[0]
            require(len(rest) == int(op == "brnil") and pc < target <= len(code) - 3)
            prefix = [quote("JMP")] if op == "jmp" else [quote("BRNIL"), operand(d)]
            decoded.append(chain(*prefix, tail=quote(unary(target-pc-1))))
        else:
            require(0 < d < int(width))
            peak = max(peak, d)
            if op == "mov":
                require(len(rest) == 1)
                decoded.append(chain(quote("MOV"), quote(unary(d)), tail=operand(rest[0])))
            else:
                decoded.append(chain(quote("OP"), quote(unary(d)), quote(ops[op]),
                                     *map(operand, rest)))
    require(peak + 1 == int(width))
    return chain(*decoded), result


def check_case(i, term):
    name = f"KV-IMAGE-{i}"
    program = ('(in-package "ACL2")\n'
               f'(defun KV-MAIN (X) (CAR (CONS {render(term, True)} (QUOTE NIL))))\n'
               '(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE KV-MAIN))\n')
    module = sp.check_output(["sh", "vm/compile.sh", "--core"],
                             input=program.encode(), timeout=120)
    (out / f"{i}.core").write_text(program)
    (out / f"{i}.vm").write_bytes(module)
    rows, operand = decode(module)
    require(operand == int(isinstance(term, tuple)))
    x, depth = render(term), unary(height(term))
    formula = f"""(defthm {name}
  (EQUAL (KB-SEEN (QUOTE NIL) (QUOTE {x}) (QUOTE (NIL))
                  (KB-RUN {rows} B ENV OPS) ENV)
         (CONS (KB-DIRECT (QUOTE {depth}) (QUOTE NIL) (QUOTE {x}) ENV OPS)
               (KS-VIEW (QUOTE (NIL)) B)))
  KEYWORD::RULE-CLASSES NIL)
"""
    proof = f"""(proof {name}
  (abbrev ?x '{x} ?d '{depth} ?h '(nil) ?rows {rows}
          ?code (ks-join (kb-gen ?d nil ?x ?h) nil))
  (have image (equal ?code ?rows)
    :by (:open kb-gen kb-test kb-yes kb-no kb-stem kb-list kb-move kb-opcode kb-lift
                kb-branch kb-choice kb-over kb-span ks-assemble ks-join ks-loc
                ks-slots ks-bump ks-insn :repeat))
  (calc (kb-seen nil ?x ?h (kb-run ?rows b env ops) env)
        = image (kb-seen nil ?x ?h (kb-run ?code b env ops) env)
        = kb-compile-correct
        (cons (kb-direct ?d nil ?x env ops) (ks-view ?h b))))
"""
    return formula, proof


cases = [check_case(i, term) for i, term in enumerate(examples)]
compare_source()
for n, ext in enumerate(("statements", "structured")):
    library = "".join(Path(__file__).with_name(f"{book}.{ext}").read_text() for book in books)
    (out / ext).write_text(library + "".join(case[n] for case in cases))
with (out / "proofs").open("wb") as stream:
    run = sp.run(["sh", "structured/compile.sh", "--check",
                  "structured/examples/empty.statements", out / "statements",
                  out / "structured"],
                 stdout=stream, stderr=sp.PIPE, timeout=100)
(out / "report").write_bytes(run.stderr)
if run.returncode or b"check: accepted" not in run.stderr.splitlines():
    raise SystemExit(run.stderr.decode())
print(len(cases), "compiler fragments accepted")
