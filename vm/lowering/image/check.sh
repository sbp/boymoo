# Run from the repository root with the Light translator built.
set -eu
src=vm/lowering/image
out=build/vm/lowering/image
mkdir -p "$out"

python3 -B vm/lowering/index/compare.py
python3 -B vm/lowering/shape/compare.py
python3 -B vm/lowering/schedule/compare.py
python3 -B vm/lowering/context/compare.py
python3 -B "$src/compare.py"
for ext in statements structured
do
    for book in lowering/pool lowering/predicates proofs/expressions \
                lowering/values proofs/index lowering/directory lowering/index/actual \
                lowering/index/id proofs/registers proofs/placement transfers/stack \
                transfers/predicate lowering/delivery lowering/shape/dispatch \
                lowering/schedule/schedule lowering/context/context lowering/image/image
    do
        cat "vm/$book.$ext"
    done > "$out/image.$ext"
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
        "$out/image.statements" "$out/image.structured" \
        > "$out/image.proofs" 2> "$out/image.log"
then
    cat "$out/image.log" >&2
    exit 1
fi
cat "$out/image.log"
grep -qx 'check: accepted' "$out/image.log"
python3 -B vm/tools/size.py "$src/image.statements" "$src/image.structured"
python3 -B vm/tools/size.py "$out/image.statements" "$out/image.structured"
python3 -B vm/tools/size.py "$out/image.proofs"
