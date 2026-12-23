# Run from the repository root with the Light translator built.
set -eu
src=vm/lowering/schedule
out=build/vm/lowering/schedule
mkdir -p "$out"

sh vm/lowering/index/check.sh
python3 -B "$src/compare.py"
for ext in statements structured
do
    cat "build/vm/lowering/index/directory.$ext" "$src/schedule.$ext" \
        > "$out/schedule.$ext"
done
if ! sh structured/compile.sh --check structured/examples/empty.statements \
        "$out/schedule.statements" "$out/schedule.structured" \
        > "$out/schedule.proofs" 2> "$out/schedule.log"
then
    cat "$out/schedule.log" >&2
    exit 1
fi
cat "$out/schedule.log"
grep -qx 'check: accepted' "$out/schedule.log"
python3 -B vm/tools/size.py "$src/schedule.statements" "$src/schedule.structured"
python3 -B vm/tools/size.py "$out/schedule.statements" "$out/schedule.structured"
python3 -B vm/tools/size.py "$out/schedule.proofs"
