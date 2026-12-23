"""From the repository root, check the function table and call targets of a recursive group."""

from pathlib import Path
import subprocess as sp


out = Path("build/vm/lowering/links")
out.mkdir(parents=True, exist_ok=True)

# The literal returned at each base case identifies its compiled body.
# A reference to the unused function would give a sixth row.
source = b"""(in-package "ACL2")
(mutual-recursion
 (COMMON-LISP::DEFUN K-A (N X)
   (IF (ZP N) (QUOTE "K-A")
     (K-C (BINARY-+ (QUOTE -1) N) (K-B (BINARY-+ (QUOTE -1) N) X))))
 (COMMON-LISP::DEFUN K-C (N X)
   (IF (ZP N) (QUOTE "K-C") (K-A (BINARY-+ (QUOTE -1) N) X)))
 (COMMON-LISP::DEFUN K-B (N X)
   (IF (ZP N) (QUOTE "K-B")
     (K-C (BINARY-+ (QUOTE -1) N) (K-D (BINARY-+ (QUOTE -1) N) X))))
 (COMMON-LISP::DEFUN K-D (N X)
   (IF (ZP N) (QUOTE "K-D") (K-B (BINARY-+ (QUOTE -1) N) X))))
(defun K-UNUSED (X) (IF X (QUOTE "K-UNUSED") X))
(defun MAIN (X)
  (IF (EQUAL X (QUOTE "")) (QUOTE "MAIN") (K-A (QUOTE 3) (K-B (QUOTE 3) X))))
"""
(out / "program.core").write_bytes(source)
module = sp.check_output(["sh", "vm/compile.sh", "--core"], input=source, timeout=30)
(out / "program.vm").write_bytes(module)

rows = iter(line.split() for line in module.decode("ascii").splitlines())
label, version, nc, np, nf = next(rows)
if (label, version, np, nf) != ("kestrel", "1", "0", "5"):
    raise ValueError("Unexpected module header")
pool = [next(rows) for _ in range(int(nc))]

# Read targets in instruction order. Each nonempty batch lists the
# requests made while draining the preceding batch of new functions.
names = []
targets = [0]
for _ in range(int(nf)):
    fn, arity, width, count = next(rows)
    code = [next(rows) for _ in range(int(count))]
    [src] = [int(row[1]) for row in code if row[0] == "ret"]
    if fn != "fn" or not -len(pool) <= src < 0:
        raise ValueError("Expected a return of a constant")
    tag, spelling = pool[-1 - src]
    name = bytes.fromhex(spelling).decode("ascii")
    if tag != "str" or name not in ("MAIN", "K-A", "K-B", "K-C", "K-D"):
        raise ValueError("Unexpected base case")
    calls = [r[0] for r in code if r[0] in ("call", "tail")]
    expected = ["tail"] if name in ("K-D", "K-C") else ["call", "tail"]
    if calls != expected or int(arity) != (1 if name == "MAIN" else 2):
        raise ValueError(f"Unexpected transfer shape in {name}")
    names.append(name)
    for row in code:
        if row[0] in ("call", "tail"):
            targets.append(int(row[2 if row[0] == "call" else 1]))
if next(rows, None) is not None:
    raise ValueError("Excess rows")

# The inner call precedes its enclosing call in each expression.
first = "MAIN K-B K-A"
second = "K-D K-C K-B K-C"
third = "K-B K-A"
requests = (first + " " + second + " " + third).split()
# The two spellings are the same table. Structured terms build dotted
# pairs with CONS, whereas Core also permits quoted dotted pairs.
table = "(" + " ".join(f"(NIL . {f})" for f in reversed(names)) + ")"
term = "(QUOTE NIL)"
for name in names:
    term = f"(CONS (CONS (QUOTE NIL) (QUOTE {name})) {term})"
books = ["lowering/pool", "proofs/expressions", "lowering/link"]


def library(ext):
    return "".join(Path(f"vm/{book}.{ext}").read_text() for book in books)


statements = [library("statements"), f"""
(defthm KQ-ROUNDS
  (EQUAL (KQ-SCAN (QUOTE ({third}))
                  (KQ-SCAN (QUOTE ({second}))
                           (KQ-SCAN (QUOTE ({first})) (QUOTE NIL))))
         {term})
  KEYWORD::RULE-CLASSES NIL)
(defthm KQ-ALL-REQUESTS
  (KQ-LINKED (KS-JOIN (QUOTE ({first}))
                      (KS-JOIN (QUOTE ({second})) (QUOTE ({third}))))
             (QUOTE NIL) {term})
  KEYWORD::RULE-CLASSES NIL)
"""]
proofs = [library("structured"), f"""
(proof kq-rounds
  (abbrev ?x '({first}) ?y '({second}) ?z '({third}))
  (calc (kq-scan ?z (kq-scan ?y (kq-scan ?x nil)))
        = kq-batch (kq-scan (ks-join ?y ?z) (kq-scan ?x nil))
        = kq-batch (kq-scan (ks-join ?x (ks-join ?y ?z)) nil)
        = (:eval) {term}))
(proof kq-all-requests
  (abbrev ?x '({first}) ?y '({second}) ?z '({third})
          ?seq (ks-join ?x (ks-join ?y ?z))
          ?q (kq-scan ?seq nil))
  (have ok (kp-ok nil) :by (calc (kp-ok nil) = (:eval) t))
  (have done (and (kp-ok ?q) (kq-linked ?seq nil ?q)) :by (kq-scan-correct ok))
  (have link (kq-linked ?seq nil ?q) :by (:prop done))
  (have actual (equal ?q {term})
    :by (calc ?q
          = kq-batch (kq-scan (ks-join ?y ?z) (kq-scan ?x nil))
          = kq-batch (kq-scan ?z (kq-scan ?y (kq-scan ?x nil)))
          = kq-rounds {term}))
  (show (kq-linked ?seq nil {term}) :by (link actual)))
"""]
for n, (target, name) in enumerate(zip(targets, requests, strict=True)):
    statements.append(f"""(defthm KQ-TARGET-{n}
  (EQUAL (KP-GET (QUOTE {target}) (QUOTE {table})) (QUOTE {name}))
  KEYWORD::RULE-CLASSES NIL)
""")
    proofs.append(f"(proof KQ-TARGET-{n} :by (:eval))\n")

(out / "links.statements").write_text("".join(statements))
(out / "links.structured").write_text("".join(proofs))
with (out / "links.proofs").open("wb") as stream:
    result = sp.run(["sh", "structured/compile.sh", "--check",
                     "structured/examples/empty.statements",
                     out / "links.statements", out / "links.structured"],
                    stdout=stream, stderr=sp.PIPE, timeout=60)
(out / "links.log").write_bytes(result.stderr)
if result.returncode or b"check: accepted" not in result.stderr.splitlines():
    raise SystemExit(result.stderr.decode("latin1"))
print(len(targets), "requests accepted from", len(names), "function rows")
