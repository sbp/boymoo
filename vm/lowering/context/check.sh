# Run from the repository root with the Light translator built.
set -eu
src=vm/lowering/context
out=build/vm/lowering/context
mkdir -p "$out"

python3 -B vm/lowering/index/compare.py
python3 -B vm/lowering/shape/compare.py
python3 -B vm/lowering/schedule/compare.py
python3 -B "$src/compare.py"
for ext in statements structured
do
    for book in lowering/pool lowering/predicates proofs/expressions \
                lowering/values proofs/index lowering/directory lowering/index/actual \
                lowering/index/id proofs/registers proofs/placement transfers/stack \
                transfers/predicate lowering/delivery lowering/shape/dispatch \
                lowering/schedule/schedule lowering/context/context
    do
        cat "vm/$book.$ext"
    done > "$out/context.$ext"
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
        "$out/context.statements" "$out/context.structured" \
        > "$out/context.proofs" 2> "$out/context.log"
then
    cat "$out/context.log" >&2
    exit 1
fi
cat "$out/context.log"
grep -qx 'check: accepted' "$out/context.log"
python3 -B vm/tools/size.py "$src/context.statements" "$src/context.structured"
python3 -B vm/tools/size.py "$out/context.statements" "$out/context.structured"
python3 -B vm/tools/size.py "$out/context.proofs"
