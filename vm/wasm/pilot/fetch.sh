# Check decoding, integer opcode lookup, frame fetch and branch selection.
# Run from the repository root.
set -eu
export LC_ALL=C
p=vm/wasm/pilot
d=build/vm/wasm/pilot
z=$d/fetch
mkdir -p "$z"
sh "$p/check.sh"

# Include the actual decoder and frame definitions in source order.
# Remove only the external prover hints for the recursive readers.
# KW-TABLE supplies the literal registry shared by decoder and executor.
python3 -B - "$d/isa.core" <<'PY' > "$z/isa.statements"
from pathlib import Path
import re
import sys


names = """
OCTET-P READ-OCTET READ-LEB READ-U32 READ-U32-VECTOR-LOOP READ-U32-VECTOR
READ-VALTYPE READ-VALTYPE-VECTOR-LOOP READ-VALTYPE-VECTOR READ-BLOCK-TYPE
READ-FUNCREF FIND-INTEGER-OPCODE FIND-INTEGER-SIGNATURE READ-ONE-INDEX
READ-TWO-INDICES READ-BRANCH-TABLE READ-INTEGER-CONSTANT READ-MEMORY-OFFSET
READ-MEMORY-INSTRUCTION READ-MISC-INSTRUCTION READ-UNSTRUCTURED-INSTRUCTION
STRUCTURED-MNEMONIC CLOSE-INSTRUCTION READ-EXPRESSION-LOOP READ-EXPRESSION
FRAME-FUNCTION FRAME-LOCALS FRAME-CODE FRAME-LABELS FRAME-DEPTH FRAME-WITH-CONTROL
""".split()
need = {"BOYMOO-ISA::WASM-" + name for name in names}
lines = Path(sys.argv[1]).read_text(encoding="latin1").splitlines()
for line in lines:
    if line.startswith("(defun ") and line.split()[1] in need:
        need.remove(line.split()[1])
        print(re.sub(r' KEYWORD::HINTS \(\("Goal" KEYWORD::IN-THEORY \(ACL2::DISABLE [^)]+\)\)\)', "", line))
if need:
    raise ValueError(sorted(need))


def extract(proc, call):
    line, = (s for s in lines if s.startswith("(defun BOYMOO-ISA::WASM-" + proc + " "))
    text = line.split("(BOYMOO-ISA::WASM-FIND-INTEGER-" + call + " ")[1]
    lo = text.index("(COMMON-LISP::QUOTE ((")
    level = 0
    for i in range(lo, len(text)):
        level += (text[i] == "(") - (text[i] == ")")
        if level == 0:
            return text[lo:i + 1]
    raise ValueError(proc)


table = extract("READ-UNSTRUCTURED-INSTRUCTION", "OPCODE")
if table != extract("EXECUTE-NUMBER-OR-ACCESS", "SIGNATURE"):
    raise ValueError("Decoder and executor have different tables")
print('(in-package "BOYMOO-ISA")')
print("(defun KW-TABLE (IGNORED) " + table + ")")
PY

awk 'FNR == NR { names[$2] = 1; next }
     $1 == "(defun" && ($2 in names || $2 == "ACL2::ASSOC-EQUAL" || $2 == "COMMON-LISP::REVAPPEND")' \
  "$d/startup.statements" bootstrap/startup-library.lisp > "$z/startup.statements"
sh prover/driver/prove.sh structured/examples/empty.statements \
   "$z/startup.statements" > "$z/startup.proofs"

cat "$d/branch.statements" "$z/isa.statements" "$p/fetch.statements" > "$z/all.statements"
cat "$p/branch.structured" "$p/fetch.structured" > "$z/all.structured"
if ! sh structured/compile.sh --check --startup-audit "$z/startup.statements" \
     "$z/all.statements" "$z/all.structured" "$z/startup.proofs" \
     > "$z/all.proofs" 2> "$z/check.log"
then
  cat "$z/check.log" >&2
  exit 1
fi
cat "$z/check.log"
test "$(cat "$z/check.log")" = 'check: accepted'
python3 -B vm/tools/size.py "$p/fetch.statements" "$p/fetch.structured"
python3 -B vm/tools/size.py "$z/all.proofs" "$z/startup.proofs"
