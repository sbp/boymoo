# Run from the repository root with the Light translator built.
set -eu
src=vm/lowering/shape
out=build/vm/lowering/shape
mkdir -p "$out"

check_book() {
    name=$1
    shift
    for ext in statements structured
    do
        for book in "$@"
        do
            cat "vm/$book.$ext"
        done > "$out/$name.$ext"
        cat "$src/$name.$ext" >> "$out/$name.$ext"
    done
    if ! sh structured/compile.sh --check structured/examples/empty.statements \
            "$out/$name.statements" "$out/$name.structured" \
            > "$out/$name.proofs" 2> "$out/$name.log"
    then
        cat "$out/$name.log" >&2
        exit 1
    fi
    cat "$out/$name.log"
    grep -qx 'check: accepted' "$out/$name.log"
    python3 -B vm/tools/size.py "$src/$name.statements" "$src/$name.structured"
    python3 -B vm/tools/size.py "$out/$name.statements" "$out/$name.structured"
    python3 -B vm/tools/size.py "$out/$name.proofs"
}

python3 -B "$src/compare.py"
check_book frame lowering/predicates account/sample account/heap \
    reference/queue reference/priority
check_book dispatch lowering/pool lowering/predicates proofs/expressions \
    lowering/values proofs/index lowering/directory lowering/index/actual \
    lowering/index/id proofs/registers proofs/placement transfers/stack \
    transfers/predicate lowering/delivery
