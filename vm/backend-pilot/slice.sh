# Extract the transitive slice for a bounded RV64 run. Each Core
# definition is on one line. Keep the package and bodies unchanged.
set -eu
d=build/vm/backend-pilot
mkdir -p "$d"
sh bootstrap/join-books.sh isa/package.lsp isa/bits/bits.lisp isa/memory/memory.lisp \
  isa/linux/linux.lisp isa/rv64/state.lisp isa/rv64/decode.lisp isa/rv64/execute.lisp \
  isa/rv64/syscall.lisp isa/rv64/step.lisp > "$d/machine.lisp"
build/light-to-native/light-to-core.native < "$d/machine.lisp" > "$d/machine.core"
grep -q '^(defun BOYMOO-ISA::RV64-RUN ' "$d/machine.core"
sed -n '1p' "$d/machine.core" > "$d/package.statements"
sed -n '
  /^(defund BOYMOO-ISA::BITS-U /,/^(defund BOYMOO-ISA::BITS-ASHR /p
  /^(defun BOYMOO-ISA::RV64-FIELDS /,/^(defund BOYMOO-ISA::RV64-DECODE-WORD /p
  /^(defun BOYMOO-ISA::RV64-ADVANCE /,/^(defun BOYMOO-ISA::RV64-EXECUTE /p
  /^(defun BOYMOO-ISA::RV64-INSTRUCTION-WORD /,/^(defun BOYMOO-ISA::RV64-RUN /p
' "$d/machine.core" | sed '
  /^(defun/!d
  /^(defund BOYMOO-ISA::BITS-NOT /d
  s/^(defund /(defun /
' >"$d/machine.statements"
