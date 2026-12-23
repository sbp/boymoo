# Run from the repository root with the Light translator built.
set -eu
src=vm/lowering/writes
out=build/vm/lowering/writes
mkdir -p "$out"

python3 -B vm/lowering/index/compare.py
python3 -B vm/lowering/shape/compare.py
python3 -B vm/lowering/schedule/compare.py
python3 -B vm/lowering/context/compare.py
for ext in statements structured
do
    for book in lowering/pool lowering/predicates proofs/expressions \
                lowering/values proofs/index lowering/directory lowering/index/actual \
                lowering/index/id proofs/registers proofs/placement transfers/stack \
                transfers/predicate lowering/delivery lowering/shape/dispatch \
                lowering/schedule/schedule lowering/context/context \
                account/sample lowering/writes/writes
    do
        cat "vm/$book.$ext"
    done > "$out/writes.$ext"
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
        "$out/writes.statements" "$out/writes.structured" \
        > "$out/writes.proofs" 2> "$out/writes.log"
then
    cat "$out/writes.log" >&2
    exit 1
fi
cat "$out/writes.log"
grep -qx 'check: accepted' "$out/writes.log"
python3 -B vm/tools/size.py "$src/writes.statements" "$src/writes.structured"
python3 -B vm/tools/size.py "$out/writes.statements" "$out/writes.structured"
python3 -B vm/tools/size.py "$out/writes.proofs"
