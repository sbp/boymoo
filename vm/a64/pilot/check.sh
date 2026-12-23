# Check the AArch64 control transfer pilot from the repository root.
set -eu
src=vm/a64/pilot
out=build/vm/a64-pilot
mkdir -p "$out"
shared=vm/backend-pilot
(
  sh vm/build.sh a64 vm/a64/pilot/control.vm build/vm/a64-pilot/control
  sh vm/build.sh macos vm/a64/pilot/control.vm build/vm/a64-pilot/darwin
)
grep -aE '^\(defun (COMMON-LISP|ACL2)::(HIDE|ZIP|MEMBER-EQL-EXEC[$]GUARD-CHECK|MEMBER-EQL-EXEC|MINUSP|ABS|NTH|NFIX|IFIX|NONNEGATIVE-INTEGER-QUOTIENT|FLOOR|EVENP|LOGNOT|EXPT|ASH|UPDATE-NTH|BINARY-LOGAND|BINARY-LOGIOR|LOGORC1|BINARY-LOGEQV|BINARY-LOGXOR) ' bootstrap/startup-library.lisp > "$out/kernel.statements"
sh prover/driver/prove.sh structured/examples/empty.statements \
    "$out/kernel.statements" > "$out/kernel.proofs"
sh bootstrap/join-books.sh isa/package.lsp isa/bits/bits.lisp isa/memory/memory.lisp \
  isa/elf/elf.lisp isa/linux/linux.lisp isa/a64/state.lisp isa/a64/decode.lisp \
  isa/a64/darwin.lisp isa/a64/system.lisp isa/a64/macho.lisp isa/a64/exec.lisp \
  isa/a64/run.lisp > "$out/isa.lisp"
build/light-to-native/light-to-core.native < "$out/isa.lisp" > "$out/isa.core"
grep -q '^(defund BOYMOO-ISA::A64-EXEC-BRANCH ' "$out/isa.core"
sed -n '
  /^(defund BOYMOO-ISA::BITS-U /,/^(defund BOYMOO-ISA::BITS-ASHR /p
  /^(defun BOYMOO-ISA::A64-REGISTERS /,/^(defund BOYMOO-ISA::A64-DECODE /p
  /^(defund BOYMOO-ISA::A64-ADVANCE-PC /,/^(defund BOYMOO-ISA::A64-CPU-STEP /p
' "$out/isa.core" | sed '
  /^[(]defun/!d
  s/^[(]defund /(defun /
' > "$out/theory.statements"
{
  grep -a '^(defpkg ' "$out/isa.core"
  sed '/::RV64-ECALL/d' "$shared/memory.statements"
  cat "$out/theory.statements" "$shared/index.statements" "$src/branch.statements" "$shared/divide.statements"
} > "$out/pilot.statements"
python3 -B "$src/control.py" "$out"
cat "$out/words.statements" "$src/compose.statements" >> "$out/pilot.statements"
cat "$shared/index.structured" "$src/branch.structured" "$shared/divide.structured" "$out/words.structured" "$src/compose.structured" > "$out/pilot.structured"
if ! sh structured/compile.sh --check --startup-audit "$out/kernel.statements" \
      "$out/pilot.statements" "$out/pilot.structured" "$out/kernel.proofs" \
      > "$out/pilot.proofs" 2> "$out/check.log"
then
  tail -c 1700 "$out/check.log" >&2
  exit 1
fi
cat "$out/check.log"
grep -qx 'check: accepted' "$out/check.log"
