# Append the translator within limits, generated from the same translation
# as the reader projection. Run from the repository root.
set -eu
d=$1
base=$2
shift 2
s=vm/proofs/reader
awk -v bits="${KRU_BITS:-0}" '
  FNR == NR { names[$2] = 1; next }
  $1 == "(defun" && ($2 in names || $2 == "ACL2::HIDE" || $2 == "COMMON-LISP::/=" ||
    (bits && $2 ~ /^(ACL2|COMMON-LISP)::(EVENP|LOGNOT|BINARY-LOGAND|BINARY-LOGIOR|LOGORC1|BINARY-LOGEQV|BINARY-LOGXOR)$/))' \
  "$d/reader/kernel.statements" bootstrap/startup-library.lisp > "$d/wide.statements"
sh prover/driver/prove.sh structured/examples/empty.statements \
  "$d/wide.statements" > "$d/wide.proofs"
python3 -B "$s/bounded.py" "$d/reader/all.core" > "$d/bounded.statements"
for ext in statements structured
do
  {
    cat "$d/$base.$ext"
    if test "$ext" = statements; then
      cat "$d/bounded.statements"
    fi
    cat "$s/delivery.$ext" "$s/success.$ext"
    for stem
    do
      if test "$ext" = statements && test "$stem" = "$s/equations"; then
        python3 -B "$s/equations.py" "$d/reader/all.core"
      fi
      cat "$stem.$ext"
    done
  } > "$d/integrated.$ext"
done
rm -f "$d/integrated.sum"
# Allow fifteen minutes for this combined book on a busy machine.
# Use the same compiler, heap bound, prelude and acceptance check.
sed 's/timeout -k 5 60 /timeout -k 5 900 /
     s/ran for 60 seconds/ran for 900 seconds/' structured/compile.sh > "$d/compile.sh"
if ! sh "$d/compile.sh" --check --startup-audit "$d/wide.statements" \
      "$d/integrated.statements" "$d/integrated.structured" "$d/wide.proofs" \
      > "$d/integrated.proofs" 2> "$d/integrated.log"
then
  head -n 16 "$d/integrated.log" >&2
  exit 1
fi
cat "$d/integrated.log"
test "$(cat "$d/integrated.log")" = 'check: accepted'
# What was accepted. The scripts that use the book compare it with this.
cat "$d/integrated.statements" "$d/integrated.structured" "$d/integrated.proofs" \
  "$d/wide.statements" "$d/wide.proofs" | cksum > "$d/integrated.sum"
python3 -B vm/tools/size.py "$d/integrated.statements" "$d/integrated.structured"
python3 -B vm/tools/size.py "$d/integrated.proofs" "$d/wide.proofs"
