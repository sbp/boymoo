# Run from the repository root.
set -eu
src=vm
out=build/vm/rename
mkdir -p "$out"
for ext in statements structured
do
  cat "$src/account/sample.$ext" "$src/account/heap.$ext" \
      "$src/account/closure.$ext" "$src/resource/threshold.$ext" \
      "$src/resource/rename.$ext" "$src/resource/roots.$ext" \
      "$src/resource/sweep.$ext" > "$out/book.$ext"
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
  "$out/book.statements" "$out/book.structured" > "$out/book.proofs" 2> "$out/report"
then
  cat "$out/report" >&2
  exit 1
fi
cat "$out/report"
grep -qx 'check: accepted' "$out/report"
python3 -B "$src/tools/size.py" "$src/resource/rename.statements" "$src/resource/rename.structured" \
    "$src/resource/roots.statements" "$src/resource/roots.structured" \
    "$src/resource/sweep.statements" "$src/resource/sweep.structured"
python3 -B "$src/tools/size.py" "$out/book.proofs"
