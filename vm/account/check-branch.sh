# Run from the repository root.
set -eu
src=vm
out=build/vm/account
mkdir -p "$out"
for ext in statements structured
do
  for book in account/sample lowering/pool lowering/predicates proofs/expressions \
      lowering/values proofs/registers proofs/placement proofs/branches transfers/stack \
      lowering/lambda proofs/nested/chain proofs/nested/physical reference/registers \
      reference/jumps reference/absolute/stream reference/absolute/flat \
      account/blocks account/flow account/branch
  do
    cat "$src/$book.$ext"
  done > "$out/branch.$ext"
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
  "$out/branch.statements" "$out/branch.structured" \
  > "$out/branch.proofs" 2> "$out/branch.report"
then
  cat "$out/branch.report" >&2
  exit 1
fi
cat "$out/branch.report"
grep -qx 'check: accepted' "$out/branch.report"
python3 -B "$src/tools/size.py" "$src/account/branch.statements" "$src/account/branch.structured"
python3 -B "$src/tools/size.py" "$out/branch.statements" "$out/branch.structured"
python3 -B "$src/tools/size.py" "$out/branch.proofs"
