# Check from the repository root with the compiled Boymoo tools.
set -eu
s=vm/backend-pilot
d=build/vm/backend-pilot
mkdir -p "$d"
(
  sh vm/build.sh rv64 vm/backend-pilot/select.vm build/vm/backend-pilot/select
)

# Import only the library operations needed by the ISA definitions.
grep -aE '^\(defun (COMMON-LISP|ACL2)::(ZIP|MEMBER-EQL-EXEC(\$GUARD-CHECK)?|MINUSP|ABS|NTH|NFIX|IFIX|NONNEGATIVE-INTEGER-QUOTIENT|FLOOR|EVENP|LOGNOT|EXPT|ASH|UPDATE-NTH|BINARY-LOGAND|BINARY-LOGIOR|LOGORC1|BINARY-LOGEQV|BINARY-LOGXOR) ' bootstrap/startup-library.lisp > "$d/kernel.statements"
sh prover/driver/prove.sh structured/examples/empty.statements "$d/kernel.statements" > "$d/kernel.proofs"
sh "$s/slice.sh"
python3 -B "$s/words.py" "$d"

cat "$d/package.statements" "$s/memory.statements" "$d/machine.statements" \
    "$s/divide.statements" "$s/index.statements" "$d/words.statements" > "$d/pilot.statements"
cat "$s/machine.structured" "$s/divide.structured" "$s/index.structured" \
    "$s/steps.structured" "$d/words.structured" > "$d/pilot.structured"
sh structured/compile.sh --startup-audit "$d/kernel.statements" \
   "$d/pilot.statements" "$d/pilot.structured" "$d/kernel.proofs" > "$d/pilot.proofs"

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

# The MOV theorem requires a full eight-byte store at its destination.
# Alter the conclusion alone and require the same certificate to fail.
sed '/^(defthm KRV-MOV$/,/KEYWORD::RULE-CLASSES/ s/(MEM-WRITE B (QUOTE 8)/(MEM-WRITE B (QUOTE 4)/' \
   "$d/all.statements" > "$d/wrong.statements"
case $(verify "$d/wrong.statements") in
  "rejected "*) echo "Wrong store width rejected" ;;
  *) exit 1 ;;
esac
grep '^(defthm KRV-' "$d/words.statements"
grep -c '^(defthm WORD-' "$d/words.statements"
python3 -B vm/tools/size.py "$d/pilot.statements" "$d/pilot.structured"
python3 -B vm/tools/size.py "$d/pilot.proofs"
wc -l "$s"/*.statements "$s"/*.structured "$s"/words.py
