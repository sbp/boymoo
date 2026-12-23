"""Generate x86-64 run theorems for the compiled select.vm.

The executable supplies the bytes. Each instruction is decoded at
every prefix length, then fetched under per-byte memory hypotheses.
The proof generator supplies concrete arithmetic witnesses for the
checker. It also checks that the instruction addresses agree with the
rows of the image. All paths refer to the repository root.
"""
from pathlib import Path
import struct
import sys

sys.path.insert(0, "vm/backend-pilot")
from words import Book, core

d = Path(sys.argv[1])
b = Book()

def show(label, left, right, methods):
    return b.lemma(label, f"(equal {left} {right})", ":by " + methods)

def primary(op, rex, effect):
    width = b.field(rex, 3, 1)
    low = b.low(3, op)
    return show(f"k64-op-{op}", f"(x64-decode-opcode {op} {rex} cursor)", effect,
        f"""(:open x64-decode-opcode x64-decode-primary x64-decode-width
             bits-bit eql eq not return-last member-equal endp atom
      :then {width} {low} :repeat)""")

primary(139, 72, "(x64-decode-binary :mov 64 t 72 cursor)")
primary(137, 72, "(x64-decode-binary :mov 64 nil 72 cursor)")
primary(133, 72, "(x64-decode-binary :test 64 nil 72 cursor)")
primary(233, 0, "(x64-decode-relative :jmp nil 4 cursor)")
primary(15, 0, "(x64-decode-0f 0 cursor)")

def quote(data):
    return "'(" + " ".join(map(str, data)) + ")"


def signed(size, left, data):
    n = len(data)
    width = size*8
    value = int.from_bytes(data, "little")
    if value >= 2**(width-1):
        raise ValueError("expected a nonnegative displacement")
    rules = [b.low(width, value), b.shift(0, 8), b.shift(1, width - 1)]
    cursor = str(left-n) if n == size else ":need-more"
    if n == size:
        cursor = "(" + cursor + ")"
    return show(f"signed-{size}-{left}-{data.hex()}", f"(x64-decode-signed {size} {quote([left, *data])})",
        f"'({value} {cursor})", f"""(:open x64-decode-signed x64-decode-unsigned x64-decode-byte bits-s
             mv-nth nfix natp posp atom not null zp
      :then {' '.join(rules)} :repeat)""")

def rex(data):
    start = int(data[0] == 72)
    op = data[start]
    rest = " ".join(map(str, data[start+1:]))
    return show("k64-header-" + data.hex(), f"(x64-decode-rex {quote([15, *data])} 0)",
                f"'({op} {72*start} ({14-start} {rest}))", "(:eval)")


def binary(data, inst, length):
    op = data[1]
    mod = data[2] if len(data) > 2 else 0
    rules = [rex(data), f"k64-op-{op}", b.field(72, 0, 1), b.field(72, 2, 1), b.field(mod, 6, 2),
             b.field(mod, 3, 3), b.low(3, mod)]
    if mod == 67:
        rules.append(signed(1,12,data[3:]))
    if not mod:
        rules.append(show("signed-empty", "(x64-decode-signed 0 :need-more)", "'(0 :need-more)", "(:eval)"))
    return show("decode-" + data.hex(), f"(x64-decode {quote(data)})",
        f"'(:ok {inst} {length})" if len(data) == length else "'(:need-more nil 0)",
        f"""(:open x64-decode x64-decode-byte x64-decode-finish
             x64-decode-binary x64-decode-reg-rm x64-decode-reg-field x64-decode-register
             x64-decode-rm x64-decode-disp-size x64-decode-memory
             bits-bit
             mv-nth nfix natp posp atom eq eql not null zp
      :then {' '.join(rules)} :repeat)""")


def branch(data, inst, length):
    size = length - 4
    op = data[0]
    rules = [rex(data), f"k64-op-{op}"]
    if len(data) >= size:
        rules.append(signed(4, 15-size, data[size:]))
    if size == 2:
        rules += [b.field(0,8,1),b.low(4,132)]
    return show("decode-" + data.hex(), f"(x64-decode {quote(data)})",
        f"'(:ok {inst} {length})" if len(data) == length else "'(:need-more nil 0)",
        f"""(:open x64-decode x64-decode-byte x64-decode-finish
             x64-decode-0f x64-decode-0f-opcode x64-decode-condition
             x64-decode-relative bits-bit mv-nth nfix natp posp atom eq eql not null zp
             return-last member-equal endp
      :then {' '.join(rules)} :repeat)""")

def decode(data, inst):
    length = len(data)
    for n in range(length+1):
        segment = data[:n]
        if n == 0 or segment == bytes([72]):
            show("decode-" + segment.hex(), f"(x64-decode {quote(segment)})",
                "'(:need-more nil 0)", "(:eval)")
        elif data[0] == 72:
            binary(segment, inst, length)
        else:
            branch(segment, inst, length)


class Steps:
    """Accumulate labeled hypotheses and their consequences."""

    def __init__(self):
        self.premises = []
        self.proof = []

    def assume(self, label, formula):
        self.premises.append((label, formula))
        self.proof.append(f"(assume {label} {formula})")

    def have(self, label, formula, how):
        self.proof.append(f"(have {label} {formula}\n    :by {how})")

    def truth(self, label, formula):
        self.have(label, formula, f"(calc {formula} = (:eval) t)")

    def text(self):
        return "\n  ".join(self.proof)

def address(a):
    return show(f"k64-addr-{a}", f"(x64-word {a})", a,
                f"(:open x64-word :then {b.low(64,a)})")

def read(tx, pos, byte):
    tx.assume(f"allow-{pos}", f"(mem-allowed-p {pos} 1 4 m)")
    tx.assume(f"byte-{pos}", f"(equal (mem-read-byte {pos} m) {byte})")

def fetch(pc, data, inst):
    """Work backwards from the last prefix, adding one fetch at a time."""
    tx = Steps()
    n = len(data)
    for pos, byte in enumerate(data):
        read(tx, pc+pos, byte)
    def cursor(i):
        return quote(data[:i][::-1])
    def goal(i):
        return f"(equal (x64-fetch-decode {pc+i} {15-i} {cursor(i)} m) (list nil '{inst} {n}))"
    for i in range(n, -1, -1):
        a = pc+i
        seg = data[:i]
        need = f"(list :ok '{inst} {n})" if i == n else "'(:need-more nil 0)"
        tx.have(f"decode-{i}", f"(equal (x64-decode (revappend {cursor(i)} nil)) {need})",
                f"(:open revappend endp atom not :then decode-{seg.hex()} :repeat)")
        if i == n:
            how = f"(k64-done decode-{i})"
        else:
            tx.truth(f"left-{i}", f"(not (zp {15-i}))")
            tx.truth(f"canonical-{i}", f"(x64-canonical-p {a})")
            tx.have(f"pc-{i}", f"(equal (x64-word (+ 1 {a})) {a+1})", f"(:open :then {address(a+1)})")
            tx.have(f"fuel-{i}", f"(equal (+ -1 {15-i}) {14-i})", "(:eval)")
            tx.have(f"stream-{i}", f"(equal (cons (mem-read-byte {a} m) {cursor(i)}) {cursor(i+1)})",
                    f"(:open :then byte-{a})")
            how = f"""((:instance k64-more (a {a+1}) (b {14-i}) (ys {cursor(i+1)}))
          left-{i} canonical-{i} allow-{a} decode-{i} pc-{i} fuel-{i} stream-{i} fetched-{i+1})"""
        tx.have(f"fetched-{i}", goal(i), how)
    tx.proof.append(f"(show {goal(0)} :by fetched-0)")
    guard = None
    for _, clause in reversed(tx.premises):
        guard = core(clause) if guard is None else f"(IF {core(clause)}\n       {guard} (QUOTE NIL))"
    b.statements.append(f"(defun K64-BYTES-{pc} (M)\n  {guard})")
    rel = f"(k64-bytes-{pc} m)"
    keys = [f"(assume bytes {rel})"] + [
        f"(have {name} {formula} :by (bytes k64-bytes-{pc}))"
        for name, formula in tx.premises]
    tx.proof = keys + tx.proof[len(tx.premises):]
    b.lemma(f"k64-fetch-{pc}", f"(implies {rel}\n           {goal(0)})", tx.text())

def half(x):
    extra = b.quotient(abs(x), 2) if x%2 else ""
    return show(f"k64-half-{x}", f"(floor {x} 2)", x//2,
                f"(:open floor = not :then {extra} :repeat)")


def binary_and(x, y):
    """Carry out the startup definition using certified floor witnesses."""
    label = f"k64-and-{x}-{y}"
    if label in b.done:
        return label
    rules = ""
    if x not in (-1, 0) and y not in (-1, 0):
        rules = f"{half(x)} {half(y)} {binary_and(x//2, y//2)}"
    return show(label, f"(acl2::binary-logand {x} {y})", x & y,
                f"(:open zip eql evenp not :then {rules} acl2::binary-logand :repeat)" if rules else "(:eval)")


def xor(x, y):
    a = binary_and(x, ~y)
    c = binary_and(y, ~x)
    z = binary_and(~(x & ~y), ~(y & ~x))
    return show(f"k64-xor-{x}-{y}", f"(acl2::binary-logxor {x} {y})", x ^ y,
                f"""(:open acl2::binary-logxor acl2::binary-logeqv acl2::logorc1 acl2::binary-logior lognot ifix not
      :then {a} {c} {z} :repeat)""")


def bitop(num, x, y, op):
    result = x & y if op == "and" else x | y
    rules = [xor(x, y), b.shift(2*result, -1), b.low(num, result)]
    return show(f"k64-{op}-{num}-{x}-{y}", f"(bits-{op} {num} {x} {y})",
                result % (1 << num),
                f"(:open bits-{op} ifix not :then {' '.join(rules)} :repeat)")

def result_flags(v):
    assert v == 0 or v == 8
    fold = v
    rules = [b.field(v, 63, 1), b.low(8, v)]
    for count in (4, 2, 1):
        rules += [b.shift(fold, -count), xor(fold, fold >> count)]
        fold ^= fold >> count
    rules.append(b.field(fold, 0, 1))
    value = 68 if v == 0 else 0
    return show(f"k64-flags-{v}", f"(x64-result-flags 64 {v})", value,
                f"""(:open x64-result-flags x64-parity-flag bits-bit
      :then {' '.join(rules)} :repeat)""")


def merge(v, f, af):
    g = 68 if v == 0 else 0
    pick = af << 64
    flags = g ^ af
    remove = f & 2261
    change = remove ^ flags
    out = f ^ change
    assert (out & 0x3f7fd5) | 2 == out
    mask = bitop(22, 0x3f7fd5, out, "and")
    fix = bitop(22, 2, out & 0x3f7fd5, "or")
    stage = f"(list r p {f} m e nil (cons {pick} q))"
    goal = f"(equal (x64-write-flags 2261 {g} 16 {stage}) (list r p {out} m e nil q))"
    rule = b.lemma(f"k64-merged-{f}-{g}-{af}", goal, f"""(have old (equal (nfix {f}) {f}) :by (:eval))
  (have nat (equal (nfix {pick}) {pick}) :by (:eval))
  (have aux (equal (bits-and 22 16 (ash {pick} -64)) {af})
        :by (:open :then {b.shift(pick,-64)} {bitop(22,16,af,"and")}))
  (have fixed (equal (x64-fix-rflags {out}) {out})
        :by (:open x64-fix-rflags :then {mask} {fix} :repeat))
  (show {goal}
        :by ((:instance k64-merge (af {af}) (gf {flags}) (removed {remove}) (change {change}))
             old nat aux {xor(g,af)} {bitop(22,2261,f,"and")} {bitop(22,2261,flags,"and")}
             {xor(remove,flags)} {xor(f,change)} fixed))""")
    return out, rule


def test(v, f, af):
    out, rule = merge(v, f, af)
    pick = af << 64
    g = 68 if v == 0 else 0
    stage = f"(list (cons {v} r) p {f} m e nil (cons {pick} q))"
    goal = f"(equal (x64-execute '(:test 64 0 0) 3 {stage}) (list (cons {v} r) h {out} m e nil q))"
    step = b.lemma(f"k64-test-{v}-{f}-{af}",
            f"(implies (and (equal (x64-word (+ (nfix p) 3)) h) (equal (x64-word h) h))\n           {goal})",
            f"""(assume pc (equal (x64-word (+ (nfix p) 3)) h) fixed (equal (x64-word h) h))
  (abbrev ?s {stage})
  (have next (equal (x64-next-rip 3 ?s) h)
        :by (:open x64-next-rip x64-rip nfix not krv-index zp
             :then krv-index-of-list car-cons cdr-cons pc :repeat))
  (have nat (equal (nfix {v}) {v}) :by (:eval))
  (have result (equal (x64-execute-binary :test 64 0 0 h ?s) (list (cons {v} r) p {out} m e nil q))
        :by (calc (x64-execute-binary :test 64 0 0 h ?s)
              = (k64-binary-test nat {b.low(64,v)} {bitop(64,v,v,"and")} {result_flags(v)})
                (x64-write-flags 2261 {g} 16 ?s)
              = {rule} (list (cons {v} r) p {out} m e nil q)))
  (show {goal} :by (k64-test next fixed result))""")
    return out, step

class Trace(Steps):
    """Connect the instruction effects by X64-RUN steps."""

    def __init__(self, number, length, flags="f", choices="q"):
        super().__init__()
        self.pc = starts[number]
        self.steps = length
        self.r, self.m = "(cons old r)", "m"
        self.flags, self.choices = flags, choices
        self.start = self.run()
        self.chain = [f"(calc {self.start}"]

    def state(self):
        return f"(list {self.r} {self.pc} {self.flags} {self.m} e nil {self.choices})"

    def run(self):
        return f"(x64-run {self.steps} {self.state()})"

    def start_step(self, n, inst):
        p = self.pc
        data = exe[p-65536:p-65536+n]
        if f"k64-fetch-{p}" not in b.done:
            decode(data, inst)
            fetch(p, data, inst)
        self.ins = "'" + inst
        self.after = p+n
        self.assume(f"bytes-{p}", f"(k64-bytes-{p} m)")
        result = f"(list nil {self.ins} {n})"
        self.have(f"code-{p}", f"(equal (x64-fetch-decode {p} 15 nil m) {result})",
                  f"(k64-fetch-{p} bytes-{p})")
        self.truth(f"natural-{p}", f"(natp {p})")
        self.have(f"ready-{p}", f"(equal (x64-fetch {self.state()}) {result})",
                  f"(k64-prepare natural-{p} code-{p})")
        self.truth(f"fuel-{p}", f"(not (zp {self.steps}))")
        self.truth(f"user-{p}", f"(not (equal (car {self.ins}) :syscall))")
        self.have(f"ok-{p}", f"(not (x64-stop {self.state()}))",
                  f"(calc (not (x64-stop {self.state()})) = (:open not :then k64-stop) t)")
        self.have(f"next-{p}", f"(equal (x64-word (+ (nfix {p}) {n})) {p+n})",
                  f"(:open nfix not :then {address(p+n)} :repeat)")
        self.have(f"fixed-{p}", f"(equal (x64-word {p+n}) {p+n})", address(p+n))

    def retire(self, rule, *, pc=None, regs=None, mem=None, shape=None, flags=None, choices=None):
        p = self.pc
        n = self.after-p
        before = self.run()
        state = self.state()
        self.pc, self.steps = pc if pc is not None else self.after, self.steps-1
        self.r, self.m = regs or self.r, mem or self.m
        self.flags, self.choices = flags or self.flags, choices or self.choices
        op = f"(x64-execute {self.ins} {n} {state})"
        if shape:
            rule = f"(calc {op} = (:eval) (x64-execute {shape} {n} {state})\n         = {rule} {self.state()})"
        self.have(f"effect-{p}", f"(equal {op} {self.state()})", rule)
        right = f"(x64-run (+ -1 {self.steps+1}) {op})"
        self.have(f"step-{p}", f"(equal {before} {right})",
                  f"(k64-progress fuel-{p} ok-{p} ready-{p} user-{p})")
        self.chain += [f"      = step-{p} {right}",
                       f"      = (:open :then effect-{p}) {self.run()}"]

    def access(self, offset, var, mode):
        self.assume(f"addr-{var}", f"(equal (x64-word (+ (nfix (nth 2 r)) {offset})) {var})")
        self.assume(f"lo-{var}", f"(x64-canonical-p {var})")
        self.assume(f"hi-{var}", f"(x64-canonical-p (+ {var} 7))")
        self.assume(f"aligned-{var}", f"(equal (bits-and 3 {var} 7) 0)")
        perm, lemma = (1, "readable") if mode == "read" else (2, "writable")
        self.assume(f"permit-{var}", f"(mem-allowed-p {var} 8 {perm} m)")
        self.have(f"safe-{var}", f"(equal (x64-data-fault {var} 8 :{mode} {self.state()}) nil)",
                  f"(k64-{lemma} lo-{var} hi-{var} permit-{var} aligned-{var})")

    def load(self, disp, value="v"):
        p = self.pc
        self.start_step(4, f"(:mov 64 0 (:m 3 nil 1 {disp}))")
        self.access(disp, "a", "read")
        self.assume("value", f"(equal (mem-read a 8 m) {value})")
        if value == "v":
            self.assume("width", "(equal (bits-u 64 v) v)")
        else:
            self.have("width", f"(equal (bits-u 64 {value}) {value})", b.low(64, int(value)))
        self.have("base", f"(equal (x64-word (+ (nfix (nth 2 r)) (+ 0 {disp}))) a)",
                  "(:open :then addr-a)")
        self.retire(f"((:instance k64-load (a a)) base safe-a value width next-{p} fixed-{p})",
                    regs=f"(cons {value} r)", shape=f"(list :mov 64 0 (list :m 3 nil 1 {disp}))")

    def store(self):
        p = self.pc
        self.start_step(4, "(:mov 64 (:m 3 nil 1 16) 0)")
        self.access(16, "b", "write")
        self.assume("unsigned", "(equal (nfix v) v)")
        self.retire(f"(k64-store addr-b safe-b unsigned width next-{p} fixed-{p})",
                    mem="(mem-write b 8 v m)")

    def jump(self, dest):
        p, target = self.pc, starts[dest]
        offset = target-p-5
        self.start_step(5, f"(:jmp {offset})")
        self.have("target", f"(equal (x64-word (+ {p+5} {offset})) {target})",
                  f"(:open :then {address(target)})")
        self.truth("valid", f"(x64-canonical-p {target})")
        self.retire(f"((:instance k64-jump (h {p+5})) next-{p} target valid {address(target)})",
                    pc=target, shape=f"(list :jmp {offset})")

    def branch(self, v, f, af):
        self.load(8, str(v))
        p = self.pc
        self.start_step(3, "(:test 64 0 0)")
        out, rule = test(v, f, af)
        self.retire(f"({rule} next-{p} fixed-{p})", flags=str(out), choices="q")
        p, dest = self.pc, starts[6]
        offset = dest-p-6
        self.start_step(6, f"(:j :e {offset})")
        self.have("zero", f"(equal (bits-bit 6 (nfix {out})) {int(v == 0)})",
                  f"(:open bits-bit nfix not :then {b.field(out,6,1)} :repeat)")
        if v == 0:
            self.have("target", f"(equal (x64-word (+ {p+6} {offset})) {dest})",
                      f"(:open :then {address(dest)})")
            self.truth("valid", f"(x64-canonical-p {dest})")
            how = f"((:instance k64-je (h {p+6})) zero next-{p} target valid {address(dest)})"
        else:
            dest = p+6
            how = f"(k64-fall-through zero next-{p} fixed-{p})"
        self.retire(how, pc=dest, shape=f"(list :j :e {offset})")

    def publish(self, name, successor):
        if self.steps or self.pc != starts[successor]:
            raise ValueError("unexpected template successor")
        self.proof.extend(self.chain + [f"      = k64-end {self.state()})"])
        guard = None
        for _, clause in reversed(self.premises):
            guard = core(clause) if guard is None else f"(IF {core(clause)}\n       {guard} (QUOTE NIL))"
        statement = f"(IMPLIES {guard}\n    (EQUAL {core(self.start)}\n           {core(self.state())}))"
        b.theorem(name, statement, self.text())

exe = (d / "select").read_bytes()
rows = list(struct.iter_unpack("<8q", exe[-512:]))
starts = [row[0] for row in rows]
if [(op, dst, x, cost) for _, op, dst, x, _, _, cost, _ in rows] != [
        (34, 1, 0, 4), (14, 1, 1, 0), (39, 2, 0, 0), (40, 1, 6, 0),
        (39, 2, -3, 2), (41, 7, 0, 0), (39, 2, 0, 1), (42, 2, 0, 1)]:
    raise ValueError("unexpected module image")
if not all(65536 <= p < 65536 + len(exe) - 512 for p in starts):
    raise ValueError("instruction outside the executable")

trace = Trace(2, 2)
trace.load(0)
trace.store()
trace.publish("k64-mov", 3)
trace = Trace(5, 1)
trace.jump(7)
trace.publish("k64-jmp", 7)

# These two boolean examples preserve IF. TEST consumes a choice
# for AF. Its value has no bearing on the subsequent JE.
for value, flags, name, row in [(0, 582, "nil", 6), (8, 530, "t", 4)]:
    for aux in (0, 16):
        trace = Trace(3, 3, str(flags), f"(cons {aux << 64} q)")
        trace.branch(value, flags, aux)
        trace.publish(f"k64-brnil-{name}-af{aux//16}", row)
b.write(d)
