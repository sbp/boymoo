# Run from the repository root with the Light translator built.
set -eu
src=vm/lowering
out=build/vm/lowering/index
mkdir -p "$out"

python3 -B "$src/index/compare.py"
for ext in statements structured
do
    for book in "$src/pool" "$src/predicates" vm/proofs/expressions \
                "$src/values" vm/proofs/index "$src/directory" \
                "$src/index/actual" "$src/index/id"
    do
        cat "$book.$ext"
    done > "$out/directory.$ext"
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
        "$out/directory.statements" "$out/directory.structured" \
        > "$out/directory.proofs" 2> "$out/directory.log"
then
    cat "$out/directory.log" >&2
    exit 1
fi
cat "$out/directory.log"
grep -qx 'check: accepted' "$out/directory.log"
python3 -B vm/tools/size.py "$src/index/"*.statements "$src/index/"*.structured
python3 -B vm/tools/size.py "$out/directory.statements" "$out/directory.structured"
python3 -B vm/tools/size.py "$out/directory.proofs"
