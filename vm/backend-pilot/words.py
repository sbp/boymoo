"""Generate concrete word obligations for the RV64 template book.

The executable supplies the words, while the expected instruction
sequences follow from the rows in select.vm. The checker verifies each
claimed decoding. Python only prepares arithmetic witnesses and proof
texts, including the quotient and remainder of nonintegral shifts.
"""

from fractions import Fraction
from pathlib import Path
import struct
import sys


class Book:
    def __init__(self):
        self.statements = ['(in-package "BOYMOO-ISA")']
        self.proofs = ['(in-package "BOYMOO-ISA")']
        self.done = set()

    def lemma(self, name, equation, proof):
        if name not in self.done:
            self.proofs.append(f"(lemma {name} {equation}\n  {proof})")
            self.done.add(name)
        return name

    def theorem(self, name, formula, proof):
        self.statements.append(f"(defthm {name.upper()}\n  {formula}\n  KEYWORD::RULE-CLASSES NIL)")
        self.proofs.append(f"(proof {name}\n  {proof})")

    def quotient(self, n, d):
        q, r = divmod(n, d)
        assert r > 0
        return self.lemma(f"quot-{n}-{d}",
                          f"(equal (nonnegative-integer-quotient {n} {d}) {q})",
                          f"""(have cert
    (equal (and (integerp {d}) (< 0 {d}) (integerp {r}) (< 0 {r})
                (< {r} {d}) (integerp {q}) (not (< {q} 0))) t) :by (:eval))
  (calc (nonnegative-integer-quotient {n} {d})
        = (:eval) (nonnegative-integer-quotient (+ {r} (* {d} {q})) {d})
        = (acl2::krv-divide-checked cert) {q})""")

    def power(self, k):
        name = f"power-{k}"
        if name in self.done:
            return name
        power = str(1 << k) if k >= 0 else f"(/ 1 {1 << -k})"
        method = ":by (:eval)"
        if k:
            prior = self.power(k-1 if k > 0 else k+1)
            method = f":by (:open expt :then {prior} zip = fix)"
        return self.lemma(name, f"(equal (expt 2 {k}) {power})", method)

    def shift(self, x, k):
        rule = self.power(k)
        y = x * Fraction(2)**k
        if y.denominator != 1:
            rule += " " + self.quotient(abs(y.numerator), y.denominator)
        return self.lemma(f"shift-{x}-{k}", f"(equal (ash {x} {k}) {y // 1})",
                          f":by (:open ash ifix floor = not :then {rule} :repeat)")

    def low(self, n, x):
        a = self.shift(x, -n)
        b = self.shift(x >> n, n)
        return self.lemma(f"low-{n}-{x}", f"(equal (bits-u {n} {x}) {x % (1 << n)})",
                          f":by (:open bits-u ifix nfix not :then {a} {b} :repeat)")

    def field(self, x, i, w):
        a = self.shift(x, -i)
        b = self.low(w, x >> i)
        return self.lemma(f"field-{x}-{i}-{w}",
                          f"(equal (bits-field {i} {w} {x}) {(x >> i) % (1 << w)})",
                          f":by (:open bits-field ifix nfix not :then {a} {b} :repeat)")

    def decode(self, word, operands):
        op, *args = operands.split()
        rules = [self.low(7, word)]
        shape = {
            "ld": "I", "jalr": "I", "addi": "I", "lui": "U", "sd": "S",
            "bne": "B", "bge": "B",
        }[op]
        if shape != "U":
            rules.extend([self.field(word, 12, 3), self.field(word, 15, 5)])
        if shape in ("S", "B"):
            rules.append(self.field(word, 20, 5))
        if shape in ("I", "U", "S"):
            rules.append(self.field(word, 7, 5))
        if shape == "I":
            rules.append(self.field(word, 20, 12))
            width, imm = 12, word >> 20
        elif shape == "U":
            rules.append(self.field(word, 12, 20))
            rules.append(self.shift(word >> 12, 12))
            width, imm = 32, word & -4096
        elif shape == "S":
            rules.append(self.field(word, 25, 7))
            rules.append(self.shift(word >> 25, 5))
            width, imm = 12, ((word >> 20) & 4064) + ((word >> 7) & 31)
        else:
            width, imm = 13, 0
            for i, w, j in [(31, 1, 12), (7, 1, 11), (25, 6, 5), (8, 4, 1)]:
                component = (word >> i) % (1 << w)
                rules.extend([self.field(word, i, w), self.shift(component, j)])
                imm += component << j
        rules.extend([self.low(width, imm), self.shift(1, width - 1)])
        numbers = " ".join(args)
        self.theorem(f"word-{word}",
                     f"(EQUAL (RV64-DECODE-WORD (QUOTE {word})) (QUOTE (KEYWORD::{op.upper()} {numbers})))",
                     f""":by (:open rv64-decode-word rv64-decode-load rv64-decode-branch
             rv64-decode-op-imm rv64-decode-store rv64-funct3 rv64-rd
             rv64-rs1 rv64-rs2 rv64-i-form rv64-i-imm rv64-u-imm
             rv64-s-imm rv64-b-imm bits-bit bits-s eql natp posp not
        :then {' '.join(rules)} :repeat)""")

    def write(self, folder):
        for suffix, lines in [("statements", self.statements), ("structured", self.proofs)]:
            (folder / f"words.{suffix}").write_text("\n\n".join(lines)+"\n")


def core(expr):
    """Expand the small set of conveniences used in the theorem statements."""
    tokens = iter(expr.replace("(", " ( ").replace(")", " ) ").split())

    def form(head):
        if head == "(":
            fn = next(tokens)
            args = []
            for token in tokens:
                if token == ")":
                    break
                args.append(form(token))
            if fn == "list":
                tail = "(QUOTE NIL)"
                for x in reversed(args):
                    tail = f"(CONS {x} {tail})"
                return tail
            name = "BINARY-+" if fn == "+" else fn.upper()
            return f"({name} {' '.join(args)})"
        if head.startswith(":"):
            return f"(QUOTE KEYWORD::{head[1:].upper()})"
        if head == "nil" or head.lstrip("-").isdigit():
            return f"(QUOTE {head.upper()})"
        return head.upper()
    return form(next(tokens))


class Trace:
    def __init__(self, book, pcs, words, i, count):
        self.book, self.pcs, self.words = book, pcs, words
        self.assumptions, self.steps = [], []
        self.pc, self.r, self.m, self.k = pcs[i], "r", "m", count
        self.start = self.run()
        self.chain = [f"(calc {self.start}"]

    def run(self):
        return f"(rv64-run {self.k} (rv64-fields {self.pc} {self.r} {self.m} e))"

    def assume(self, name, formula):
        self.assumptions.append((name, formula))

    def have(self, name, formula, how):
        self.steps.append(f"(have {name} {formula}\n    :by {how})")

    def truth(self, name, formula, how="(:eval)"):
        self.have(name+"-t", f"(equal {formula} t)", how)
        self.have(name, formula, f"(acl2::krv-assert {name}-t)")

    def start_step(self, target):
        pc = self.pc
        word, op = self.words[pc]
        self.op = "'(:" + op + ")"
        self.state = f"(rv64-fields {pc} {self.r} {self.m} e)"
        self.dest = target
        self.assume(f"allowed-{pc}", f"(mem-allowed-p {pc} 4 4 m)")
        self.assume(f"code-{pc}", f"(equal (mem-read {pc} 4 m) {word})")
        self.truth(f"more-{pc}", f"(not (zp {self.k}))")
        self.truth(f"aligned-{pc}", f"(rv64-aligned-p {pc} 2)",
                   f"(:open rv64-aligned-p :then {self.book.low(2, pc)})")
        self.have(f"instruction-{pc}", f"(equal (rv64-decode-word (mem-read {pc} 4 m)) {self.op})",
                  f"(:open :then code-{pc} word-{word})")
        self.truth(f"user-{pc}", f"(not (equal (car {self.op}) :ecall))")
        self.have(f"next-{pc}", f"(equal (bits-u 64 (+ {pc} {target-pc})) {target})",
                  f"(:open :then {self.book.low(64, target)})")

    def finish_step(self, rule, regs, mem="m", shape=None):
        pc = self.pc
        result = f"(rv64-fields {self.dest} {regs} {mem} e)"
        effect = f"(list nil {result})"
        op = f"(rv64-execute {self.op} {self.state})"
        if shape:
            expanded = f"(rv64-execute {shape} {self.state})"
            rule = f"(calc {op} = (:eval) {expanded}\n         = {rule} {effect})"
        self.have(f"effect-{pc}", f"(equal {op} {effect})", rule)
        right = f"(rv64-run (+ -1 {self.k}) {result})"
        self.have(f"step-{pc}", f"(equal {self.run()} {right})",
                  f"""((:instance krv-retire (op {self.op})) more-{pc}
          aligned-{pc} instruction-{pc} user-{pc} effect-{pc})""")
        self.pc, self.r, self.m, self.k = self.dest, regs, mem, self.k-1
        self.chain.extend([f"      = step-{pc} {right}",
                           f"      = (:open) {self.run()}"])

    def load(self, disp):
        pc = self.pc
        self.start_step(pc+4)
        self.assume("src", f"(equal (bits-u 64 (+ (nth 17 r) {disp})) a)")
        self.assume("sa", "(rv64-aligned-p a 3)")
        self.assume("sr", "(mem-allowed-p a 8 1 m)")
        self.assume("value", "(equal (bits-u 64 (mem-read a 8 m)) v)")
        self.have("address", f"(equal (bits-u 64 (+ (rv64-reg 18 {self.state}) {disp})) a)",
                  "(:open rv64-reg rv64-writable-register-p posp :then krv-fields-regs src)")
        self.finish_step(f"((:instance krv-load (a a)) address value next-{pc})",
                         "(update-nth 9 v r)", shape=f"(list :ld 10 18 {disp})")

    def store(self):
        pc = self.pc
        self.start_step(pc+4)
        self.assume("dst", "(equal (bits-u 64 (+ (nth 17 r) 16)) b)")
        self.assume("da", "(rv64-aligned-p b 3)")
        self.assume("dw", "(mem-allowed-p b 8 2 m)")
        self.have("output", f"(equal (bits-u 64 (+ (rv64-reg 18 {self.state}) 16)) b)",
                  "(:open :then krv-get-18 dst)")
        self.have("saved", f"(equal (rv64-reg 10 {self.state}) v)", "krv-get-10")
        self.finish_step(f"(krv-store output saved next-{pc})", self.r, "(mem-write b 8 v m)")

    def branch(self, nil):
        pc = self.pc
        target = pc + (4 if nil else 12)
        self.start_step(target)
        test = "(equal v 0)" if nil else "(not (equal v 0))"
        self.assume("input", test)
        if nil:
            self.have("test", f"(equal (nth 9 {self.r}) 0)",
                      "(:open :then krv-read-after-write input)")
            self.finish_step(f"(krv-beq-fallthrough test next-{pc})", self.r)
        else:
            self.have("test", f"(not (equal (nth 9 {self.r}) 0))",
                      "(krv-read-after-write input)")
            self.truth("aligned-skip", f"(rv64-aligned-p (+ {pc} 12) 2)",
                       f"(:open rv64-aligned-p :then {self.book.low(2, target)})")
            self.finish_step(f"(krv-bne test aligned-skip next-{pc})", self.r)

    def jump(self, index):
        start, target = self.pc, self.pcs[index]
        hi = (target + 2048) & -4096
        lo = target - hi
        self.start_step(start + 4)
        self.have("high", f"(equal (bits-u 64 {hi}) {hi})", self.book.low(64, hi))
        self.finish_step(f"(krv-lui high next-{start})",
                         f"(update-nth 30 {hi} {self.r})", shape=f"(list :lui 31 {hi})")
        self.start_step(target)
        self.have("saved-hi", f"(equal (nth 30 {self.r}) {hi})", "krv-read-after-write")
        self.have("addr", f"(equal (bits-u 64 (+ {hi} {lo})) {target})",
                  f"(:open :then {self.book.low(64, target)})")
        a, b = self.book.shift(target, -1), self.book.shift(target >> 1, 1)
        self.have("even", f"(equal (ash (ash {target} -1) 1) {target})", f"(:open :then {a} {b})")
        self.truth("ja", f"(rv64-aligned-p {target} 2)",
                   f"(:open rv64-aligned-p :then {self.book.low(2, target)})")
        self.finish_step(f"((:instance krv-jalr (n {hi})) saved-hi addr even ja {self.book.low(64, target)})",
                         self.r, shape=f"(list :jalr 0 31 {lo})")

    def publish(self, name, successor):
        if self.k != 0 or self.pc != self.pcs[successor]:
            raise ValueError("unexpected template successor")
        final = f"(list :steps (rv64-fields {self.pc} {self.r} {self.m} e))"
        self.chain[-1] += f"\n      = krv-end {final})"
        guard = "(QUOTE T)"
        for _, clause in reversed(self.assumptions):
            guard = f"(IF {core(clause)}\n       {guard} (QUOTE NIL))" if guard != "(QUOTE T)" else core(clause)
        statement = f"(IMPLIES {guard}\n    (EQUAL {core(self.start)}\n           {core(final)}))"
        proof = [f"(assume {n} {a})" for n, a in self.assumptions]
        self.book.theorem(name, statement, "\n  ".join(proof + self.steps + self.chain))


def select(exe, alignment):
    # This module ends in the eight 64-byte instruction records.
    rows = list(struct.iter_unpack("<8q", exe[-512:]))
    starts = [row[0] for row in rows]
    if [(op, d, x, cost) for _, op, d, x, _, _, cost, _ in rows] != [
            (34, 1, 0, 4), (14, 1, 1, 0), (42, 2, 0, 0), (43, 1, 6, 0),
            (42, 2, -3, 2), (44, 7, 0, 0), (42, 2, 0, 1), (45, 2, 0, 1)]:
        raise ValueError("unexpected module image")
    if not all(65536 <= p < 65536 + len(exe) - 512 and p % alignment == 0 for p in starts):
        raise ValueError("instruction outside the executable")

    return starts


def sample(folder):
    exe = (folder / "select").read_bytes()
    starts = select(exe, 4)

    def jump(i):
        upper = (starts[i] + 2048) & -4096
        return [f"lui 31 {upper}", f"jalr 0 31 {starts[i] - upper}"]

    plans = {
        2: ["ld 10 18 0", "sd 18 10 16"],
        3: ["ld 10 18 8", "bne 10 0 12", *jump(6)],
        4: ["addi 20 20 2", "bge 20 0 8", "jalr 0 27 -132", "ld 10 26 16", "sd 18 10 16"],
        5: jump(7),
        6: ["addi 20 20 1", "bge 20 0 8", "jalr 0 27 -132", "ld 10 18 0", "sd 18 10 16"],
    }
    book = Book()
    unique, words = {}, {}
    for i, plan in plans.items():
        p = starts[i]
        if p + 4*len(plan) != starts[i+1]:
            raise ValueError("unexpected template length")
        for j, op in enumerate(plan):
            pc = p + j*4
            word, = struct.unpack_from("<I", exe, pc - 65536)
            words[pc] = (word, op)
            if word not in unique:
                book.decode(word, op)
                unique[word] = op
            if op != unique[word]:
                raise ValueError("inconsistent intended instruction")
    trace = Trace(book, starts, words, 2, 2)
    trace.load(0)
    trace.store()
    trace.publish("krv-mov", 3)
    trace = Trace(book, starts, words, 3, 2)
    trace.load(8)
    trace.branch(False)
    trace.publish("krv-brnil-nonnil", 4)
    trace = Trace(book, starts, words, 5, 2)
    trace.jump(7)
    trace.publish("krv-jmp", 7)
    trace = Trace(book, starts, words, 3, 4)
    trace.load(8)
    trace.branch(True)
    trace.jump(6)
    trace.publish("krv-brnil-nil", 6)
    book.write(folder)


if __name__ == "__main__":
    sample(Path(sys.argv[1]))
