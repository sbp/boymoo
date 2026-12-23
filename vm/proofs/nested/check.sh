# Check the nested lambda book and its dependencies from the repository root.
set -eu
src=vm
out=build/vm/proofs/nested
mkdir -p "$out"
for type in statements structured
do
  for book in proofs/expressions proofs/registers proofs/placement proofs/branches \
              transfers/stack lowering/lambda proofs/nested/chain proofs/nested/physical
  do
    cat "$src/$book.$type"
  done > "$out/chain.$type"
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
        "$out/chain.statements" "$out/chain.structured" \
        > "$out/chain.proofs" 2> "$out/chain.log"
then
  cat "$out/chain.log" >&2
  exit 1
fi
cat "$out/chain.log"
grep -qx 'check: accepted' "$out/chain.log"
python3 -B "$src/tools/size.py" "$src/proofs/nested/physical.statements" \
  "$src/proofs/nested/physical.structured"
python3 -B "$src/tools/size.py" "$src/proofs/nested/chain.statements" \
  "$src/proofs/nested/chain.structured"
python3 -B "$src/tools/size.py" "$out/chain.statements" "$out/chain.structured"
python3 -B "$src/tools/size.py" "$out/chain.proofs"
