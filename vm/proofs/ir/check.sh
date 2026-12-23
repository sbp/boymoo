# Check the numeric lowering against an empty library at the project root.
set -eu
src=vm/proofs/ir
out=build/vm/ir
sh "$src/base.sh"
books="a-slots b-rows c-compose d-code e-effect f-scope g-pair h-branch i-tree"
set --
for ext in statements structured
do
  cat "$out/base-audit.$ext" > "$out/ir.$ext"
  for book in $books
  do
    set -- "$@" "$src/$book.$ext"
    cat "$src/$book.$ext" >> "$out/ir.$ext"
  done
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
  "$out/ir.statements" "$out/ir.structured" > "$out/ir.proofs" 2> "$out/ir.log"
then
  cat "$out/ir.log" >&2
  exit 1
fi
cat "$out/ir.log"
test "$(cat "$out/ir.log")" = 'check: accepted'
python3 -B vm/tools/size.py "$@"
python3 -B vm/tools/size.py "$out/ir.statements" "$out/ir.structured"
python3 -B vm/tools/size.py "$out/ir.proofs"
