# Verify execution of the physical rows at every source call.
# Run from the repository root.
set -eu
src=vm/proofs/bodies
out=build/vm/bodies
mkdir -p "$out"
sh vm/proofs/compose/check.sh
sh vm/proofs/lower/check.sh
python3 -B "$src/merge.py" "$out/joint" build/vm/compose/compose build/vm/lower/lower
python3 -B vm/lowering/image/audit.py "$out/joint" \
  KLV-RETURN KLV-EXECUTE KLG-LAW-KEY KLT-START KUE-EXECUTE KUF-REFUSAL \
  KUD-COVER KUD-FIRST KTF-INDEX KTO-AGREE KUE-WITNESS
books="a-entry b-world c-evaluate d-program"
set --
for ext in statements structured
do
  cat "$out/joint-audit.$ext" > "$out/bodies.$ext"
  for book in $books
  do
    set -- "$@" "$src/$book.$ext"
    cat "$src/$book.$ext" >> "$out/bodies.$ext"
  done
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
  "$out/bodies.statements" "$out/bodies.structured" > "$out/bodies.proofs" 2> "$out/bodies.log"
then
  head -n 16 "$out/bodies.log" >&2
  exit 1
fi
cat "$out/bodies.log"
test "$(cat "$out/bodies.log")" = 'check: accepted'
python3 -B vm/tools/size.py "$@"
python3 -B vm/tools/size.py "$out/bodies.statements" "$out/bodies.structured"
python3 -B vm/tools/size.py "$out/bodies.proofs"
