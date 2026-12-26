"""Generate checked fetch, decode and step obligations for both A64 images."""

from pathlib import Path
import re
import struct
import sys

sys.path.insert(0, "vm/backend-pilot")
from words import Book, core


def decode(book, word, instr):
    fields = [(26, 3), (26, 5), (31, 1)]
    rules = []
    op = instr.split()[0]
    if op != "b":
        fields.append((25, 6))
    if op == "br":
        fields.extend([(10, 11), (0, 5), (21, 4), (5, 5)])
    else:
        if op == "b":
            fields.append((0, 26))
            width, imm = 26, word % (1 << 26)
        else:
            fields.extend([(24, 1), (0, 5), (5, 19)])
            width, imm = 19, (word >> 5) % (1 << 19)
        rules.extend([book.low(width, imm), book.shift(1, width - 1), book.shift(imm, 2)])
    rules.extend(book.field(word, i, w) for i, w in fields)
    book.theorem(f"kap-decode-{word}",
                 f"(EQUAL (A64-DECODE (QUOTE {word})) (QUOTE (KEYWORD::{instr.upper()})))",
                 f""":by (:open a64-decode a64-decode-group a64-decode-branch
            a64-decode-branch-register a64-decode-width bits-bit bits-s eql natp posp not
       :then {' '.join(rules)} :repeat)""")


def membership(book, groups, op):
    member = []
    for i, group in enumerate(groups):
        options = group.split()
        match = f":{op}"
        result = "nil"
        if match in options:
            result = "'(" + " ".join(options[options.index(match):]) + ")"
        member.append(book.lemma(f"kap-{op}-group-{i}",
                                  f"(equal (member-equal {match} '({group})) {result})",
                                  ":by (:eval)"))
        if result != "nil":
            break
    return " ".join(member)


def load(book, groups, word):
    fields = [(26, 3), (25, 1), (0, 5), (5, 5), (30, 2), (22, 2), (24, 6), (10, 12)]
    rules = [book.field(word, i, w) for i, w in fields]
    rules += [book.shift(1, 3), book.shift(0, 3),
              book.lemma("kap-group-load", "(equal (member-equal 6 '(2 6)) '(6))", ":by (:eval)")]
    book.theorem(f"kap-decode-{word}",
                 f"(EQUAL (A64-DECODE (QUOTE {word})) (QUOTE (KEYWORD::LOAD 8 0 26 KEYWORD::OFFSET 0)))",
                 f""":by (:open a64-decode a64-decode-group a64-decode-memory
            bits-bit return-last eql natp not
       :then {' '.join(rules)} :repeat)""")
    stmt = f"""(implies (if (kap-at {word} m) (kap-frame v m) nil)
                       (equal (a64-cpu-step m) (list nil (kap-loaded v m))))"""
    book.theorem("kap-load", core(stmt),
                 f"""(assume ready (kap-at {word} m))
  (assume frame (kap-frame v m))
  (have fetched (equal (a64-fetch m) '(:load 8 0 26 :offset 0))
    :by (calc (a64-fetch m)
          = ((:instance kap-fetch (word {word})) ready) (a64-decode {word})
          = kap-decode-{word} '(:load 8 0 26 :offset 0)))
  (have get (equal (a64-exec-transfer t 8 0 nil 26 :offset 0 m)
                   (list nil (kap-loaded v m)))
        :by ((:instance kap-get (v v)) frame))
  (show (equal (a64-cpu-step m) (list nil (kap-loaded v m)))
    :by (:open a64-cpu-step a64-execute return-last eql eq
         :then fetched {membership(book, groups, 'load')} get :repeat))""")


def step(book, groups, word, instr, name, effect, rule, value=None):
    op, rest = instr.split(" ", 1)
    before = f"(kap-at {word} m)"
    assumptions = [f"(assume ready {before})"]
    if value:
        assumptions.append(f"(assume input {value})")
        before = f"(if {before} {value} nil)"
        rule += " input"
    if op == "b":
        args = f"(cons {rest} nil)"
    else:
        args = f"'({rest})"
    book.theorem(name, core(f"(implies {before} (equal (a64-cpu-step m) (list nil {effect})))"),
                 f"""{' '.join(assumptions)}
  (have fetched (equal (a64-fetch m) '(:{instr}))
    :by (calc (a64-fetch m)
          = ((:instance kap-fetch (word {word})) ready) (a64-decode {word})
          = kap-decode-{word} '(:{instr})))
  (have branch (equal (a64-exec-branch :{op} '({rest}) m) {effect})
    :by (calc (a64-exec-branch :{op} '({rest}) m)
          = (:eval) (a64-exec-branch :{op} {args} m)
          = ({rule}) {effect}))
  (show (equal (a64-cpu-step m) (list nil {effect}))
    :by (:open a64-cpu-step a64-execute return-last eql
         :then fetched {membership(book, groups, op)} branch :repeat))""")


def sample(folder):
    # Both files embed a vector of two branches directly before row zero.
    # The first goes to the entry of the program, here right behind it. The
    # second goes back to the code that stores the answer and leaves, which
    # begins with these two instructions. Row zero begins with the count of
    # its instructions. Check all four rows at fixed offsets relative to the
    # vector.
    finish = struct.pack("<2I", 0xf9002b80, 0xd2800000)  # str x0, [x28, #80]; mov x0, #0
    resumption = re.compile(re.escape(struct.pack("<I", 0x14000002)) + rb"...\x17"
                            + re.escape(struct.pack("<2I", 0xb1000718, 0x54000047)), re.DOTALL)
    images = []
    for image in ("control", "darwin"):
        data = (folder / image).read_bytes()
        found = [match.start() for match in resumption.finditer(data)]
        if len(found) != 1:
            raise ValueError(f"{image} has no unique resumption vector")
        vector = found[0]
        back = struct.unpack_from("<I", data, vector + 4)[0]
        target = vector + 4 + 4 * ((back & 0x3ffffff) - (1 << 26))
        if data[target:target + 8] != finish:
            raise ValueError(f"{image}: the branch back does not reach the code that stores the answer")
        images.append(struct.unpack_from("<31I", data, vector))
    if images[0] != images[1]:
        raise ValueError("the two instruction sequences differ")
    book = Book()
    for i, instr in [(6, "cbnz 64 0 8"), (7, "b 20"), (11, "b 28"), (-1, "br 16")]:
        decode(book, images[0][i], instr)
    execute = next(line for line in (folder / "theory.statements").read_text().splitlines()
                   if line.startswith("(defun BOYMOO-ISA::A64-EXECUTE "))
    groups = [part.replace("KEYWORD::", ":").lower() for part in
              re.findall(r"COMMON-LISP::QUOTE [(](KEYWORD::[^)]+)[)]", execute)]
    code = images[0]
    load(book, groups, code[5])
    zero = "(equal (a64-read-reg 0 64 nil m) 0)"

    def advance(d):
        return f"(a64-set-pc (+ (a64-pc m) {d}) m)"

    step(book, groups, code[6], "cbnz 64 0 8", "kap-take", advance(4), "kap-nil", zero)
    step(book, groups, code[6], "cbnz 64 0 8", "kap-skip", advance(8), "kap-nonnil", f"(not {zero})")
    step(book, groups, code[7], "b 20", "kap-to-trap", advance(20), "kap-jump")
    step(book, groups, code[11], "b 28", "kap-to-ret", advance(28), "kap-jump")
    step(book, groups, code[-1], "br 16", "kap-resume",
         "(a64-set-pc (a64-read-reg 16 64 nil m) m)", "kap-return")
    book.write(folder)


if __name__ == "__main__":
    sample(Path(sys.argv[1]))
