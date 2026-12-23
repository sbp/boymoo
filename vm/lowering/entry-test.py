"""Check the value, instruction count and peak storage of a compiled dispatcher.

Run from the repository root. The generated equations
hold for arbitrary caller registers and constant pools.
"""

from pathlib import Path
import subprocess as sp
import sys

sys.path.insert(0, "vm/tools")
from host import MACHINES, for_host  # noqa: E402


out = Path("build/vm/lowering/entry")
out.mkdir(parents=True, exist_ok=True)
formals = "V0 V1 V2 V3 V4 V5".split()
caller = "A B C D E F".split()
indices = {name: i for i, name in enumerate(caller)}
indices.update(NIL=-1, T=-2)
# Each call names the formal returned by its callee. The seventh
# transfer calls the first function again with different arguments.
calls = [
    (0, "F A B C D E"),
    (1, "D A F NIL B C"),
    (2, "F B E A C D"),
    (3, "T D E B A A"),
    (4, "A T F D B E"),
    (5, "T C B E D C"),
    (0, "D T T B F E"),
]


def emit(i, args):
    terms = [v if v in caller else f"(QUOTE {v})" for v in args.split()]
    return f"(K-PICK-{i} {' '.join(terms)})"


invocations = [emit(i, args) for i, args in calls]
definitions = ["(in-package \"ACL2\")"]
for i, v in enumerate(formals):
    other = " ".join(x for x in formals if x != v)
    definitions.append(f"(defun K-PICK-{i} ({' '.join(formals)}) "
                       f"(DECLARE (IGNORE {other})) {v})")
definitions.append(f"""(defun K-DISPATCH (A B C D E F)
  (IF {invocations[0]}
      (IF {invocations[1]} {invocations[2]} {invocations[3]})
    (IF {invocations[4]} {invocations[5]} {invocations[6]})))
(defun MAIN (X) (K-DISPATCH X X X X X X))""")
source = ("\n".join(definitions) + "\n").encode("ascii")
(out / "program.core").write_bytes(source)
module = sp.check_output(["sh", "vm/compile.sh", "--core"], input=source, timeout=30)
(out / "program.vm").write_bytes(module)


def require(ok):
    if not ok:
        raise ValueError("The execution or module disagrees with the source program")


rows = iter(line.split() for line in module.decode("ascii").splitlines())
require(next(rows) == ["kestrel", "1", "2", "0", "8"])
require(next(rows) == ["nil"] and next(rows) == ["t"])
functions = []
arities = []
widths = []
for arity in [1] + [6] * 7:
    tag, count, width, n = next(rows)
    require(tag == "fn" and int(count) == arity and int(width) >= arity)
    arities.append(int(count))
    widths.append(int(width))
    functions.append([next(rows) for _ in range(int(n))])
require(next(rows, None) is None)
require(widths == [1, 7] + [6] * 6)
require(functions[0] == [["tail", "1"] + ["0"] * 6])
transfers = [row for row in functions[1] if row[0] in ("call", "tail")]
require([row[0] for row in transfers] == ["call", "call", "tail", "tail",
                                         "call", "tail", "tail"])


def operand(i):
    # A true tag selects a pool cell. The remaining length is the index.
    fields = (["T"] + ["NIL"] * (-1 - i)) if i < 0 else ["NIL"] * (1 + i)
    return "(" + " ".join(fields) + ")"


def quote(seq):
    return "(QUOTE (" + " ".join(seq) + "))" if seq else "(QUOTE NIL)"


books = ("resource/reverse", "lowering/pool", "lowering/predicates", "proofs/expressions",
         "lowering/values", "lowering/formals", "proofs/registers",
         "proofs/placement", "transfers/stack", "reference/registers",
         "reference/entry")


def library(ext):
    return "".join(Path(f"vm/{book}.{ext}").read_text() for book in books)


statements = [library("statements")]
proofs = [library("structured")]
names = [f'"ACL2::{name}"' for name in formals]
# All transfers share the same six formals. Prove the projection
# at each formal once with arbitrary remaining operands.
for j, formal in enumerate(names):
    proofs.append(f"""(lemma kf-formal-{j}
  (implies (equal (len q) {j})
           (equal (kd-read {j} (kd-args (kd-sources (ks-join q (cons x b)) d) r))
                  (kt-read x r d)))
  (assume size (equal (len q) {j}))
  (abbrev ?p {quote(names[:j])} ?v {formal} ?a {quote(names[j+1:])}
          ?s (ks-join q (cons x b))
          ?i (ks-find ?v (kc-formals (ks-join ?p (cons ?v ?a)) 0)))
  (have h (not (consp (kp-search ?v ?p)))
    :by (calc (not (consp (kp-search ?v ?p))) = (:eval) t))
  (have e (equal (len ?p) (len q))
    :by (calc (len ?p) = (:eval) {j} = size (len q)))
  (calc (kd-read {j} (kd-args (kd-sources ?s d) r))
        = (:eval) (kd-read ?i (kd-args (kd-sources ?s d) r))
        = (kf-entry h e) (kt-read x r d)))
""")

for n, (row, (i, args)) in enumerate(zip(transfers, calls, strict=True)):
    target, *sources = map(int, row[2:] if row[0] == "call" else row[1:])
    require(target == 2 + i and len(sources) == 6)
    [[op, returned]] = functions[target]
    require(op == "ret" and 0 <= int(returned) < 6)
    vector = list(map(operand, sources))
    # For the formal used by RET, use the actual return operand from
    # the module. Check the other slots directly by register number.
    for j, arg in enumerate(args.split()):
        src = returned if j == i else str(j)
        value = operand(indices[arg])
        name = f"KF-ROW-{n}-{j}"
        statements.append(f"""(defthm {name}
  (EQUAL (KD-READ (QUOTE {src}) (KD-ARGS (KD-SOURCES {quote(vector)} D) R))
         (KT-READ (QUOTE {value}) R D))
  KEYWORD::RULE-CLASSES NIL)
""")
        proofs.append(f"""(proof {name}
  (abbrev ?q {quote(vector[:j])} ?x (quote {value}) ?b {quote(vector[j+1:])})
  (have e (equal (len ?q) {j}) :by (:eval))
  (calc (kd-read {src} (kd-args (kd-sources {quote(vector)} d) r))
        = (:eval) (kd-read {j} (kd-args (kd-sources (ks-join ?q (cons ?x ?b)) d) r))
        = (kf-formal-{j} e) (kt-read ?x r d)))
""")

# Prove the effect of one transfer followed by a register return.
statements.append("""(defun KF-LEAF (X S P)
  (KT-RETURN (KS-GET X (KT-REGS (CAR S))) S))
(defun KF-PROJECT (X OPS R P)
  (KD-READ (LEN X) (KD-ARGS (KD-SOURCES OPS P) R)))
(defthm KF-LEAF-CALL
  (EQUAL (KF-LEAF X (KT-CALL D (CONS F (CONS PAD OPS)) S P) P)
         (CONS (KT-STORE D (KF-PROJECT X OPS (KT-REGS (CAR S)) P)
                         (KT-ADVANCE (CAR S)))
               (CDR S)))
  KEYWORD::RULE-CLASSES NIL)
(defthm KF-LEAF-TAIL
  (EQUAL (KF-LEAF X (KT-TAIL (CONS F (CONS PAD OPS)) S P) P)
         (KT-RETURN (KF-PROJECT X OPS (KT-REGS (CAR S)) P) S))
  KEYWORD::RULE-CLASSES NIL)
(defun KF-STACK (PC R)
  (CONS (CONS (QUOTE NIL) (CONS R (CONS (QUOTE 1) PC))) (QUOTE NIL)))
(defun KF-CALL-REGS (PC X D F OPS R P)
  (KT-REGS (CAR (KF-LEAF X (KT-CALL D (CONS F (CONS (QUOTE NIL) OPS))
                                    (KF-STACK PC R) P) P))))
(defun KF-TAIL-VALUE (PC X F OPS R P)
  (CDR (KF-LEAF X (KT-TAIL (CONS F (CONS (QUOTE NIL) OPS)) (KF-STACK PC R) P) P)))
""")
proofs.append("""(lemma kf-project-exact
  (equal (ks-get x (kt-load ops r p pad)) (kf-project x ops r p))
  :by (kd-short-frame kf-project kd-read-exact kd-args-exact))
(lemma kf-call-args
  (equal (kt-regs (car (kt-call d (cons f (cons pad ops)) s p)))
         (kt-load ops (kt-regs (car s)) p pad))
  :by (kt-call kt-enter kt-regs cdr-cons car-cons))
(lemma kf-tail-args
  (equal (kt-regs (car (kt-tail (cons f (cons pad ops)) s p)))
         (kt-load ops (kt-regs (car s)) p pad))
  :by (kt-tail kt-enter kt-regs cdr-cons car-cons))
(proof kf-leaf-call
  :by (kf-leaf kt-call-return kf-call-args kf-project-exact))
(proof kf-leaf-tail
  :by (kf-leaf kt-tail-return kf-tail-args kf-project-exact))
(lemma kf-call-effect
  (equal (kf-call-regs pc x d f ops r p)
         (kd-write (len d) (kd-read (len x) (kd-args (kd-sources ops p) r)) r))
  :by (:open kf-call-regs :then kf-leaf-call kf-project kf-stack
             kt-regs kt-advance kt-store car-cons cdr-cons kd-write-exact :repeat))
(lemma kf-tail-effect
  (equal (kf-tail-value pc x f ops r p)
         (kd-read (len x) (kd-args (kd-sources ops p) r)))
  :by (:open kf-tail-value :then kf-leaf-tail kt-return kf-project kf-stack
             kt-regs car-cons cdr-cons :repeat))
""")
for i in range(7):
    proofs.append(f"""(lemma kf-index-{i}
  (equal (len {quote(["NIL"] * i)}) {i})
  :by (:eval))
""")

# The same Core definitions occur in the compiler input and the
# statements whose results the proof compares with KF-RUN.
statements.append("\n".join(definitions) + "\n")
# An execution yields a value paired with ticks and peak stack bytes.
# Prefixing N ticks with maximum stack charge B adds the times and
# takes the larger of the two peaks.
statements.append("""(defun KF-MAX (A B)
  (IF (< A B) B A))
(defun KF-MORE (N B TRACE)
  (CONS (BINARY-+ N (CAR TRACE)) (KF-MAX B (CDR TRACE))))
(defun KF-STEP (N B NEXT)
  (CONS (CAR NEXT) (KF-MORE N B (CDR NEXT))))
""")
proofs.append("""(lemma kf-step-pair
  (equal (kf-step n b (cons v q)) (cons v (kf-more n b q)))
  :by (kf-step car-cons cdr-cons))
(lemma kf-factor
  (equal (if test (cons a q) (cons b q)) (cons (if test a b) q))
  (abbrev ?g (equal (if test (cons a q) (cons b q)) (cons (if test a b) q)))
  (cases
    (case test (show ?g))
    (case (not test) (show ?g))))
""")


# Read the signed module into a table indexed by function number.
# Each row contains arity, register count and the instruction sequence.
def listing(i, body):
    code = " ".join("(" + " ".join(row).upper() + ")" for row in body)
    return f"({arities[i]} {widths[i]} {code})"


# KF-AT reads a field by blocks of four. KF-UNARY and KF-SIGNED
# translate the signed integers into the transfer model's operands.
# KF-RUN spends one unit of its bound per dispatcher instruction.
# Each transfer includes the single RET of the selected leaf.
table = quote([listing(i, fn) for i, fn in enumerate(functions)])
statements.append(f"""(defun KF-TABLE NIL {table})
(defun KF-FOUR (XS)
  (CDR (CDR (CDR (CDR XS)))))
(defun KF-AT (N XS)
  (IF (< N (QUOTE 4)) (KD-READ N XS)
    (IF (< N (QUOTE 8)) (KD-READ (BINARY-+ (QUOTE -4) N) (KF-FOUR XS))
      (KD-READ (BINARY-+ (QUOTE -8) N) (KF-FOUR (KF-FOUR XS))))))
(defun KF-FRAME (F)
  (K-FRAME (CAR (CDR (KF-AT F (KF-TABLE))))))
(defun KF-CODE (F)
  (CDR (CDR (KF-AT F (KF-TABLE)))))
(defun KF-ROW (PC)
  (KF-AT PC (KF-CODE (QUOTE 1))))
(defun KF-UNARY (N)
  (IF (ZP N) (QUOTE NIL) (CONS (QUOTE NIL) (KF-UNARY (BINARY-+ (QUOTE -1) N)))))
(defun KF-SIGNED (N)
  (IF (< N (QUOTE 0))
      (CONS (QUOTE T) (KF-UNARY (BINARY-+ (QUOTE -1) (UNARY-- N))))
    (CONS (QUOTE NIL) (KF-UNARY N))))
(defun KF-OPERANDS (XS)
  (IF (CONSP XS)
      (CONS (KF-SIGNED (CAR XS)) (KF-OPERANDS (CDR XS)))
    (QUOTE NIL)))
(defun KF-CALLP (PC)
  (EQUAL (CAR (KF-ROW PC)) (QUOTE CALL)))
(defun KF-BRANCHP (PC)
  (EQUAL (CAR (KF-ROW PC)) (QUOTE BRNIL)))
(defun KF-FIELD (PC)
  (CAR (CDR (KF-ROW PC))))
(defun KF-XFER (PC)
  (IF (KF-CALLP PC) (CDR (CDR (KF-ROW PC))) (CDR (KF-ROW PC))))
(defun KF-TARGET (PC)
  (CAR (KF-XFER PC)))
(defun KF-SOURCES (PC)
  (KF-OPERANDS (CDR (KF-XFER PC))))
(defun KF-ONE-RETURN (CODE)
  (IF (EQUAL (CAR (CAR CODE)) (QUOTE RET))
      (IF (CDR CODE) (QUOTE NIL)
        (IF (< (CAR (CDR (CAR CODE))) (QUOTE 0)) (QUOTE NIL) (QUOTE T)))
    (QUOTE NIL)))
(defun KF-LEAFP (PC)
  (IF (IF (KF-CALLP PC) (QUOTE T) (EQUAL (CAR (KF-ROW PC)) (QUOTE TAIL)))
      (KF-ONE-RETURN (KF-CODE (KF-TARGET PC)))
    (QUOTE NIL)))
(defun KF-RESULT-INDEX (PC)
  (KF-UNARY (CAR (CDR (CAR (KF-CODE (KF-TARGET PC)))))))
(defun KF-RUN (N PC R P)
  (IF (CONSP N)
      (IF (KF-BRANCHP PC)
          (KF-STEP (QUOTE 1) (KF-FRAME (QUOTE 1))
            (IF (KD-READ (KF-FIELD PC) R)
                (KF-RUN (CDR N) (BINARY-+ (QUOTE 1) PC) R P)
              (KF-RUN (CDR N) (CAR (CDR (CDR (KF-ROW PC)))) R P)))
        (IF (KF-LEAFP PC)
            (IF (KF-CALLP PC)
                (KF-STEP (QUOTE 2) (BINARY-+ (KF-FRAME (QUOTE 1)) (KF-FRAME (KF-TARGET PC)))
                  (KF-RUN (CDR N) (BINARY-+ (QUOTE 1) PC)
                    (KF-CALL-REGS PC (KF-RESULT-INDEX PC) (KF-UNARY (KF-FIELD PC))
                                  (KF-TARGET PC) (KF-SOURCES PC) R P) P))
              (CONS (KF-TAIL-VALUE PC (KF-RESULT-INDEX PC) (KF-TARGET PC) (KF-SOURCES PC) R P)
                    (CONS (QUOTE 2) (KF-MAX (KF-FRAME (QUOTE 1)) (KF-FRAME (KF-TARGET PC))))))
          (QUOTE NIL)))
    (QUOTE NIL)))
""")
proofs.append("""(termination kf-unary :measure (acl2-count n)
  :by ("built-in-clause-1" "built-in-clause-9"))
(termination kf-operands :measure (acl2-count xs)
  :by ("built-in-clause-1" "built-in-clause-3"))
(termination kf-run :measure (acl2-count n)
  :by ("built-in-clause-1" "built-in-clause-3"))
(lemma kf-branch-step
  (implies (and (consp n) (kf-branchp pc))
           (equal (kf-run n pc r p)
                  (kf-step 1 (kf-frame 1)
                    (if (kd-read (kf-field pc) r)
                        (kf-run (cdr n) (+ 1 pc) r p)
                      (kf-run (cdr n) (car (cdr (cdr (kf-row pc)))) r p)))))
  (assume ok (consp n))
  (assume branch (kf-branchp pc))
  (abbrev ?g (equal (kf-run n pc r p)
                    (kf-step 1 (kf-frame 1)
                      (if (kd-read (kf-field pc) r)
                          (kf-run (cdr n) (+ 1 pc) r p)
                        (kf-run (cdr n) (car (cdr (cdr (kf-row pc)))) r p)))))
  (cases
    (case (kd-read (kf-field pc) r) (show ?g :by (kf-run ok branch)))
    (case (not (kd-read (kf-field pc) r)) (show ?g :by (kf-run ok branch)))))
""")

def frame(f):
    return f"(K-FRAME (QUOTE {widths[f]}))"


# The bound is the number of dispatcher rows remaining on a path.
# At every conditional the two continuations have the same length.
depth = {}
for pc in reversed(range(len(functions[1]))):
    op, *fields = functions[1][pc]
    depth[pc] = 1 if op == "tail" else depth[pc + 1] + 1
    n = quote(["NIL"] * depth[pc])
    m = quote(["NIL"] * (depth[pc] - 1))
    # First unfold just the instruction at this address. The checker
    # then evaluates the lookup and decoding functions on the table.
    tests = [f"(CONSP {n})"]
    if op == "brnil":
        test, jump = fields
        require(test == "6" and pc < int(jump) < len(functions[1]))
        require(depth[pc + 1] == depth[int(jump)])
        tests.append(f"(KF-BRANCHP {pc})")
        step = f"""(KF-STEP 1 (KF-FRAME 1)
          (IF (KD-READ (KF-FIELD {pc}) R)
              (KF-RUN (CDR {n}) (+ 1 {pc}) R D)
            (KF-RUN (CDR {n}) (CAR (CDR (CDR (KF-ROW {pc})))) R D)))"""
        body = f"""(KF-STEP 1 {frame(1)}
          (IF (KD-READ {test} R)
              (KF-RUN {m} {pc + 1} R D)
            (KF-RUN {m} {jump} R D)))"""
    else:
        require(op in ("call", "tail"))
        tests.extend([f"(NOT (KF-BRANCHP {pc}))", f"(KF-LEAFP {pc})"])
        if op == "call":
            dest, *fields = fields
            require(dest == "6")
        target, *sources = map(int, fields)
        [[_, src]] = functions[target]
        ops = quote(list(map(operand, sources)))
        x = quote(["NIL"] * int(src))
        if op == "call":
            tests.append(f"(KF-CALLP {pc})")
            step = f"""(KF-STEP 2 (+ (KF-FRAME 1) (KF-FRAME (KF-TARGET {pc})))
              (KF-RUN (CDR {n}) (+ 1 {pc})
                (KF-CALL-REGS {pc} (KF-RESULT-INDEX {pc}) (KF-UNARY (KF-FIELD {pc}))
                              (KF-TARGET {pc}) (KF-SOURCES {pc}) R D) D))"""
            dst = quote(["NIL"] * int(dest))
            regs = f"(KF-CALL-REGS {pc} {x} {dst} {target} {ops} R D)"
            body = f"(KF-STEP 2 (+ {frame(1)} {frame(target)}) (KF-RUN {m} {pc + 1} {regs} D))"
        else:
            tests.append(f"(NOT (KF-CALLP {pc}))")
            step = f"""(CONS (KF-TAIL-VALUE {pc} (KF-RESULT-INDEX {pc}) (KF-TARGET {pc})
                          (KF-SOURCES {pc}) R D)
                  (CONS 2 (KF-MAX (KF-FRAME 1) (KF-FRAME (KF-TARGET {pc})))))"""
            result = f"(KF-TAIL-VALUE {pc} {x} {target} {ops} R D)"
            body = f"(CONS {result} (CONS 2 (KF-MAX {frame(1)} {frame(target)})))"
    checks = "\n".join(f"  (have h{i} {t} :by (calc {t} = (:eval) t))"
                       for i, t in enumerate(tests))
    rule = "kf-branch-step" if op == "brnil" else "kf-run"
    facts = " ".join(f"h{i}" for i in range(len(tests)))
    proofs.append(f"""(lemma kf-pc-{pc}
  (equal (kf-run {n} {pc} r d) {body})
{checks}
  (calc (kf-run {n} {pc} r d)
        = ({rule} {facts}) {step}
        = (:eval) {body}))
""")

dispatch = f"(KF-RUN {quote(['NIL'] * depth[0])} (QUOTE 0)"

inputs = " ".join(f"(KT-READ (QUOTE {operand(i)}) R D)" for i in range(6))
statements.append(f"""(defthm KF-DISPATCH-CORRECT
  (EQUAL {dispatch} R D) (CONS (K-DISPATCH {inputs}) (CONS (QUOTE 8) (QUOTE 136))))
  KEYWORD::RULE-CLASSES NIL)
""")
h = quote(["NIL"] * 6)
proofs.append(f"""(lemma kf-test
  (equal (kd-read 6 (kd-write 6 v r)) v)
  (abbrev ?h {h})
  (calc (kd-read 6 (kd-write 6 v r))
        = (:eval) (kd-read (len ?h) (kd-write (len ?h) v r))
        = (kd-read-exact kd-write-exact ks-get-set) v))
""")
for i in range(6):
    proofs.append(f"""(lemma kf-keep-{i}
  (equal (kt-read (quote {operand(i)}) (kd-write 6 v r) d)
         (kt-read (quote {operand(i)}) r d))
  (abbrev ?s (quote {operand(i)}) ?h {h})
  (have ok (kt-allowed ?s ?h) :by (calc (kt-allowed ?s ?h) = (:eval) t))
  (calc (kt-read ?s (kd-write 6 v r) d)
        = (:eval) (kt-read ?s (kd-write (len ?h) v r) d)
        = (kd-write-exact kt-keep-read ok) (kt-read ?s r d)))
""")
# The closed cost equation serves as a rewrite rule for the proof.
# Two tests, each preceded by a leaf call, lead to one tail transfer.
peak = f"(BINARY-+ {frame(1)} {frame(2)})"
cost = f"(CONS (QUOTE 2) (KF-MAX {frame(1)} {frame(2)}))"
for _ in range(2):
    cost = f"(KF-MORE (QUOTE 2) {peak} (KF-MORE (QUOTE 1) {frame(1)} {cost}))"
proofs.append(f"""(lemma kf-dispatch-cost
  (equal {cost} (cons 8 136))
  :by (:eval))
""")
rules = ["K-DISPATCH", "KF-TEST", "KF-FACTOR", "KF-STEP-PAIR", "KF-DISPATCH-COST"]
rules.extend(["KF-CALL-EFFECT", "KF-TAIL-EFFECT"])
rules.extend(f"KF-INDEX-{i}" for i in range(7))
rules.extend(f"KF-PC-{pc}" for pc in range(len(functions[1])))
rules.extend(f"KF-ROW-{n}-{i}" for n, (i, _) in enumerate(calls))
rules.extend(f"KF-KEEP-{i}" for i in range(6))
rules.extend(f"K-PICK-{i}" for i in range(6))
proofs.append(f"(proof KF-DISPATCH-CORRECT :by (:rewrite* {' '.join(rules)}))\n")

# The wrapper performs a single tail transfer with six copies of
# register zero. Instantiate the dispatcher's theorem on that frame.
actuals = quote([operand(int(x)) for x in functions[0][0][2:]])
start = f"(KD-ARGS (KD-SOURCES {actuals} P) (CONS X (QUOTE NIL)))"
statements.append(f"""(defun KF-START-TRACE (X P)
  (IF (EQUAL (KF-CODE (QUOTE 0)) (QUOTE ((TAIL 1 0 0 0 0 0 0))))
      (KF-STEP (QUOTE 1) (KF-FRAME (QUOTE 0))
        {dispatch}
          (KD-ARGS (KD-SOURCES (KF-OPERANDS (CDR (CDR (CAR (KF-CODE (QUOTE 0)))))) P)
                   (CONS X (QUOTE NIL))) P))
    (QUOTE NIL)))
(defthm KF-PREPARE
  (EQUAL (KF-START-TRACE X P) (KF-STEP (QUOTE 1) {frame(0)} {dispatch} {start} P)))
  KEYWORD::RULE-CLASSES NIL)
(defthm KF-MAIN-CORRECT
  (EQUAL (KF-START-TRACE X P) (CONS (MAIN X) (CONS (QUOTE 9) (QUOTE 136))))
  KEYWORD::RULE-CLASSES NIL)
(defthm KF-IDENTITY
  (EQUAL (MAIN X) X)
  KEYWORD::RULE-CLASSES NIL)
(defun KF-FINAL (X TRACE)
  (CONS (CAR TRACE)
        (CONS (CAR (CDR TRACE))
              (BINARY-+ (CDR (CDR TRACE)) (K-STORAGE X)))))
(defthm KF-EXACT
  (EQUAL (KF-FINAL X (KF-START-TRACE X (QUOTE (NIL T))))
         (CONS X (CONS (QUOTE 9) (BINARY-+ (QUOTE 136) (K-STORAGE X)))))
  KEYWORD::RULE-CLASSES NIL)
""")
proofs.append(f"""(proof kf-prepare
  (have ok (equal (kf-code 0) (quote ((tail 1 0 0 0 0 0 0)))) :by (:eval))
  (calc (kf-start-trace x p)
        = (kf-start-trace ok)
          (kf-step 1 (kf-frame 0)
            {dispatch}
              (kd-args (kd-sources (kf-operands (cdr (cdr (car (kf-code 0))))) p)
                       (cons x nil)) p))
        = (:eval) (kf-step 1 {frame(0)} {dispatch} {start} p))))
(lemma kf-cost
  (equal (kf-more 1 {frame(0)} (cons 8 136)) (cons 9 136))
  :by (:eval))
""")
proofs.append(f"""(lemma kf-start
  (equal {start} (list x x x x x x))
  (calc {start}
        = kd-args-exact (kt-args {actuals} (cons x nil) p)
        = (:open kt-args kt-read ks-get :then car-cons cdr-cons "consp-cons" :repeat)
          (list x x x x x x)))
""")
for i in range(6):
    proofs.append(f"""(lemma kf-in-{i}
  (equal (kt-read (quote {operand(i)}) (list x x x x x x) p) x)
  :by (:open kt-read ks-get :then car-cons cdr-cons "consp-cons" :repeat))
""")
access = " ".join(f"kf-in-{i}" for i in range(6))
picks = " ".join(f"k-pick-{i}" for i in range(6))
proofs.append(f"""(proof kf-main-correct
  :by (:rewrite* kf-prepare
                 kf-dispatch-correct kf-start main
                 {access} kf-step-pair kf-cost))
(proof kf-identity
  :by (:rewrite* main k-dispatch {picks} sp-if-same))
(proof kf-exact
  :by (kf-final kf-main-correct kf-identity car-cons cdr-cons))
""")
for ext, events in (("statements", statements), ("structured", proofs)):
    (out / ("example." + ext)).write_text("".join(events[1:]))
    (out / ("rows." + ext)).write_text("".join(events))
with (out / "rows.proofs").open("wb") as stream:
    result = sp.run(["sh", "structured/compile.sh", "--check",
                     "structured/examples/empty.statements",
                     out / "rows.statements", out / "rows.structured"],
                    stdout=stream, stderr=sp.PIPE, timeout=60)
(out / "rows.log").write_bytes(result.stderr)
if result.returncode or b"check: accepted" not in result.stderr.splitlines():
    raise SystemExit(result.stderr.decode("latin1"))
print(len(transfers) * len(formals), "parameter reads accepted from", len(transfers), "transfers")
print("KF-LEAF-CALL, KF-LEAF-TAIL and KF-PREPARE accepted")
print("KF-DISPATCH-CORRECT, KF-MAIN-CORRECT and KF-EXACT accepted")

# The startup frame, the dispatcher and its callees contain no heap
# allocation. Each result must be the same string supplied as input.
tables = b"""(table BOYMOO-PROGRAM KEYWORD::ENTRY (QUOTE MAIN))
(table BOYMOO-PROGRAM KEYWORD::TARGET KEYWORD::X64)
"""


def exercise(stem, program, image, inputs):
    path = out / (stem + ".vm")
    path.write_bytes(image)
    native = out / (stem + ".native")
    native.write_bytes(sp.check_output(["build/compiler/compiler-2"],
                                       input=for_host(program + tables), timeout=60))
    native.chmod(0o700)
    for data in inputs:
        require(sp.check_output([native], input=data, timeout=20) == data)
        peak = 144 + 8 * ((len(data) + 7) // 8)
        for name, driver in MACHINES:
            result = sp.run(["sh", driver, path], input=data,
                            capture_output=True, check=True, timeout=20)
            counts = f"{name} instructions 9 peak-bytes {peak}\n".encode()
            if result.stdout != data or result.stderr != counts:
                raise ValueError(f"{name} disagrees at input length {len(data)} in {stem}")


def octets(n):
    return bytes(range(256)) * (n // 256) + bytes(range(n % 256))


lengths = (0, 1, 7, 8, 9, 15, 16, 17, 256, 8388592, 8388593, 8388601)
exercise("program", source, module, map(octets, lengths))
print(len(lengths), "input lengths matched KF-EXACT")

# Force each of the four paths. Only the expected result slot receives
# a string. The other slots receive immediate truth values, so taking
# another exit would make the VM refuse the result.
paths = ("T NIL NIL NIL X T", "NIL X NIL NIL NIL T",
         "NIL T X NIL NIL NIL", "NIL NIL NIL X NIL NIL")
for n, path in enumerate(paths):
    stem = f"path-{n}"
    args = " ".join(x if x == "X" else f"(QUOTE {x})" for x in path.split())
    program = source.replace(b"X X X X X X", args.encode("ascii"))
    (out / (stem + ".core")).write_bytes(program)
    image = sp.check_output(["sh", "vm/compile.sh", "--core"], input=program, timeout=30)
    numbers = {"T": "-2", "NIL": "-1", "X": "0"}
    operands = " ".join(numbers[x] for x in path.split()).encode("ascii")
    require(image == module.replace(b"tail 1 0 0 0 0 0 0\n", b"tail 1 " + operands + b"\n"))
    exercise(stem, program, image, [b"\x00input\xff"])
print(len(paths), "control paths matched")
