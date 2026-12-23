# Run from the repository root.
set -eu
src=vm/lowering
out=build/vm/lowering
mkdir -p "$out"
check_book() {
    book=$1
    shift
    for ext in statements structured
    do
        for file in "$@" "$src/$book"
        do
            cat "$file.$ext"
        done > "$out/$book.$ext"
    done
    sh structured/compile.sh --check structured/examples/empty.statements \
        "$out/$book.statements" "$out/$book.structured" \
        > "$out/$book.proofs" 2> "$out/$book.log" ||
        { cat "$out/$book.log" >&2; exit 1; }
    cat "$out/$book.log"
    grep -qx 'check: accepted' "$out/$book.log"
}
check_book pool
check_book link "$src/pool" vm/proofs/expressions
check_book predicates
check_book values "$src/pool" "$src/predicates" vm/proofs/expressions
check_book formals "$src/pool" "$src/predicates" vm/proofs/expressions "$src/values"
check_book directory "$src/pool" "$src/predicates" vm/proofs/expressions \
    "$src/values" vm/proofs/index
check_book delivery vm/proofs/expressions vm/proofs/registers \
    vm/proofs/placement vm/transfers/stack
check_book lambda vm/proofs/expressions vm/proofs/registers \
    vm/proofs/placement vm/transfers/stack vm/proofs/branches
check_book calls vm/proofs/expressions vm/proofs/registers \
    vm/proofs/placement vm/proofs/trace vm/transfers/stack \
    vm/proofs/branches "$src/lambda"
