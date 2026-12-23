# Run from the repository root.
set -eu
src=vm
out=build/vm/cycle
mkdir -p "$out"
sh vm/compile.sh --core < "$src/resource/cycle.core" > "$out/compiled.vm"
cmp "$src/resource/cycle.vm" "$out/compiled.vm"

for ext in statements structured
do
  for book in resource/reverse account/sample account/heap account/closure \
              resource/threshold resource/live resource/bridge resource/run \
              resource/rename resource/cycle
  do
    cat "$src/$book.$ext"
  done > "$out/book.$ext"
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
  "$out/book.statements" "$out/book.structured" > "$out/book.proofs" 2> "$out/report"
then
  cat "$out/report" >&2
  exit 1
fi
cat "$out/report"
grep -qx 'check: accepted' "$out/report"
python3 -B "$src/tools/size.py" "$src/resource/cycle.statements" "$src/resource/cycle.structured"
python3 -B "$src/tools/size.py" "$out/book.proofs"
