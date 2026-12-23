# Check scheduler progress against the translator within limits, starting
# from an empty proof library. Run from the repository root.
set -eu
src=vm/lowering/progress
out=build/vm/lowering/progress
mkdir -p "$out"

for ext in statements structured
do
    for book in lowering/pool lowering/predicates proofs/expressions \
                lowering/values proofs/index lowering/directory lowering/index/actual \
                lowering/index/id proofs/registers proofs/placement transfers/stack \
                transfers/predicate lowering/delivery lowering/shape/dispatch \
                lowering/schedule/schedule lowering/context/context lowering/image/image \
                lowering/progress/progress
    do
        cat "vm/$book.$ext"
    done > "$out/progress.$ext"
done

python3 -B vm/tools/size.py "$src/progress.statements" "$src/progress.structured"
python3 -B vm/lowering/image/audit.py "$out/progress" KSP-PROGRESS
