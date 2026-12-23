# Check from the repository root using the compiled Boymoo tools.
set -eu
s=vm/x64/pilot
d=build/vm/x64-pilot
r=vm/backend-pilot
mkdir -p "$d"
(
  sh vm/build.sh x64 vm/backend-pilot/select.vm build/vm/x64-pilot/select
)
sh bootstrap/join-books.sh isa/package.lsp isa/bits/bits.lisp isa/memory/memory.lisp \
  isa/elf/elf.lisp isa/linux/linux.lisp isa/x64/state.lisp isa/x64/decode.lisp \
  isa/x64/linux.lisp isa/x64/execute.lisp isa/x64/run.lisp > "$d/isa.lisp"
build/light-to-native/light-to-core.native < "$d/isa.lisp" > "$d/isa.core"
grep -q '^(defun BOYMOO-ISA::X64-RUN ' "$d/isa.core"


# Import the arithmetic, sequence and bit operations used by these books.
grep -aE '^\(defun (COMMON-LISP|ACL2)::(REVAPPEND|MIN|HIDE|ZIP|MEMBER-EQL-EXEC(\$GUARD-CHECK)?|MINUSP|ABS|NTH|NFIX|IFIX|NONNEGATIVE-INTEGER-QUOTIENT|FLOOR|EVENP|LOGNOT|EXPT|ASH|UPDATE-NTH|BINARY-LOGAND|BINARY-LOGIOR|LOGORC1|BINARY-LOGEQV|BINARY-LOGXOR) ' bootstrap/startup-library.lisp > "$d/kernel.statements"
sh prover/driver/prove.sh structured/examples/empty.statements "$d/kernel.statements" > "$d/kernel.proofs"

# Keep the Core bodies from the ISA. Defund controls rewriting in ACL2.
sed -n '
  /^(defund BOYMOO-ISA::BITS-U /,/^(defund BOYMOO-ISA::BITS-ASHR /p
  /^(defun BOYMOO-ISA::X64-WORD /,/^(defun BOYMOO-ISA::X64-DECODE /p
  /^(defun BOYMOO-ISA::X64-CANONICAL-P /,/^(defun BOYMOO-ISA::X64-RUN /p
' "$d/isa.core" | sed '
  /^[(]defun/!d
  s/^[(]defund /(defun /
' > "$d/theory.statements"
{
  grep -a '^(defpkg ' "$d/isa.core"
  sed '/::RV64-ECALL/d' "$r/memory.statements"
  cat "$s/memory.statements" "$d/theory.statements" "$r/index.statements" "$r/divide.statements"
} > "$d/base.statements"
cat "$s/machine.structured" "$r/index.structured" "$r/divide.structured" > "$d/base.structured"
python3 -B "$s/bytes.py" "$d"
cat "$d/base.statements" "$d/words.statements" > "$d/pilot.statements"
cat "$d/base.structured" "$s/fetch.structured" "$s/move.structured" \
    "$s/branch.structured" "$d/words.structured" > "$d/pilot.structured"

# Give the compiler five minutes for the generated prefix proofs.
sed 's/timeout -k 5 60 /timeout -k 5 300 /
     s/ran for 60 seconds/ran for 300 seconds/' structured/compile.sh > "$d/compile.sh"
if ! sh "$d/compile.sh" --startup-audit "$d/kernel.statements" \
      "$d/pilot.statements" "$d/pilot.structured" "$d/kernel.proofs" \
      > "$d/pilot.proofs" 2> "$d/check.log"
then
  tail -c 1700 "$d/check.log" >&2
  exit 1
fi

for ext in statements proofs
do
  cat "structured/prelude/prelude.$ext" "$d/pilot.$ext" > "$d/all.$ext"
done
verify() {
  sh compiler/check.sh --startup-audit "$d/kernel.statements" \
    "$1" "$d/all.proofs" "$d/kernel.proofs"
}
result=$(verify "$d/all.statements")
printf '%s\n' "$result"
test "$result" = accepted

# Change one premise byte of the store instruction. Its REX prefix
# selects the operand width. Require the same certificate to fail.
awk '/^[(]defun K64-BYTES-/ { ++count }
     count == 2 { sub(/[(]QUOTE 72[)][)]/, "(QUOTE 64))") }
     { print }' "$d/all.statements" > "$d/wrong.statements"
case $(verify "$d/wrong.statements") in
  "rejected "*) echo "Wrong REX prefix rejected" ;;
  *) exit 1 ;;
esac
grep '^(defthm K64-' "$d/words.statements"
python3 -B vm/tools/size.py "$d/pilot.statements" "$d/pilot.structured"
python3 -B vm/tools/size.py "$d/pilot.proofs"
wc -l "$s"/*.statements "$s"/*.structured "$s"/bytes.py
