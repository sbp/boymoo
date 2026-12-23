# From the repository root, compile the book and require full acceptance.
set -eu
src=vm/proofs
out=build/vm/proofs
mkdir -p "$out"
for type in statements structured
do
  for book in expressions registers placement branches trace index
  do
    cat "$src/$book.$type"
  done > "$out/expressions.$type"
  cat "vm/lowering/predicates.$type" "vm/transfers/stack.$type" \
      "vm/transfers/predicate.$type" "vm/lowering/delivery.$type" "$src/frame.$type" \
      "vm/lowering/lambda.$type" "$src/source.$type" "$src/binding.$type" >> "$out/expressions.$type"
done
status=0
sh structured/compile.sh --check structured/examples/empty.statements \
  "$out/expressions.statements" "$out/expressions.structured" \
  > "$out/expressions.proofs" 2> "$out/report" || status=1
cat "$out/report"
grep -qx 'check: accepted' "$out/report" || exit 1
exit "$status"
