# Compare native and guest checker verdicts. Generate the selected
# certificates from the repository root before running this test.
set -eu
fast=
suite=
for option
do
    case "$option:$suite" in
        --fast:*) fast=--fast ;;
        --reference-proofs:|--translation-proofs:|--entry-proofs:|\
        --equality-proofs:|--directory-proofs:|--shape-proofs:|\
        --nested-proofs:|--schedule-proofs:|--absolute-proofs:|--flat-proofs:|\
        --context-proofs:|--transfer-proofs:|--branch-proofs:|--image-proofs:|\
        --graph-proofs:|--ladder-proofs:|--unique-proofs:|--writes-proofs:|\
        --tree-proofs:|--slots-proofs:|--progress-proofs:|--price-proofs:)
            suite=$option ;;
        *)
            echo 'Usage: sh vm/test-checker.sh [--fast] [SUITE]' >&2
            echo 'Suites include --reference-proofs, --translation-proofs, --entry-proofs,' >&2
            echo '--equality-proofs, --directory-proofs, --shape-proofs,' >&2
            echo '--nested-proofs, --schedule-proofs, --absolute-proofs, --flat-proofs,' >&2
            echo '--context-proofs, --transfer-proofs, --branch-proofs, --image-proofs,' >&2
            echo '--graph-proofs, --ladder-proofs, --unique-proofs, --writes-proofs,' >&2
            echo '--tree-proofs, --slots-proofs, --progress-proofs and --price-proofs.' >&2
            exit 2
            ;;
    esac
done

joint=build/vm/check
case "$suite" in
    --reference-proofs)
        out=build/vm/checker-reference
        joint=build/vm/reference-proofs
        books="queue registers"
        prepare="sh vm/reference/check.sh"
        ;;
    --equality-proofs)
        out=build/vm/checker-equality
        joint=build/vm/reference-equality
        books=equality
        prepare="sh vm/reference/check.sh --equality"
        ;;
    --directory-proofs)
        out=build/vm/checker-directory
        joint=build/vm/lowering/index
        books=directory
        prepare="sh vm/lowering/index/check.sh"
        ;;
    --shape-proofs)
        out=build/vm/checker-shape
        joint=build/vm/lowering/shape
        books="frame dispatch"
        prepare="sh vm/lowering/shape/check.sh"
        ;;
    --schedule-proofs|--context-proofs|--image-proofs|--writes-proofs)
        section=${suite#--}
        books=${section%-proofs}
        out=build/vm/checker-$books
        joint=build/vm/lowering/$books
        prepare="sh vm/lowering/$books/check.sh"
        ;;
    --progress-proofs)
        out=build/vm/checker-progress
        joint=build/vm/lowering/progress
        books=progress-audit
        prepare="sh vm/lowering/progress/check.sh"
        ;;
    --branch-proofs)
        out=build/vm/checker-branch
        joint=build/vm/account
        books=branch
        prepare="sh vm/account/check-branch.sh"
        ;;
    --graph-proofs|--unique-proofs|--price-proofs)
        section=${suite#--}
        books=${section%-proofs}
        out=build/vm/checker-$books
        joint=build/vm/transfers
        prepare="sh vm/transfers/check.sh --$books"
        ;;
    --transfer-proofs)
        out=build/vm/checker-transfer
        joint=build/vm/transfers
        books=numeric
        prepare="sh vm/transfers/check.sh --numeric"
        ;;
    --ladder-proofs)
        out=build/vm/checker-ladder
        joint=build/vm/reference-ladder
        books=ladder
        prepare='python3 -B vm/reference/absolute/ladder.py'
        ;;
    --flat-proofs|--tree-proofs|--slots-proofs)
        section=${suite#--}
        books=${section%-proofs}
        out=build/vm/checker-$books
        joint=build/vm/reference-$books
        prepare="sh vm/reference/check.sh --$books"
        ;;
    --absolute-proofs)
        out=build/vm/checker-absolute
        joint=build/vm/reference-absolute
        books=stream
        prepare="sh vm/reference/check.sh --absolute"
        ;;
    --nested-proofs)
        out=build/vm/checker-nested
        joint=build/vm/proofs/nested
        books=chain
        prepare="sh vm/proofs/nested/check.sh"
        ;;
    --translation-proofs)
        out=build/vm/checker-translation
        books=translation
        prepare="sh vm/check.sh --translation"
        ;;
    --entry-proofs)
        out=build/vm/checker-entry
        joint=build/vm/lowering/entry
        books=rows
        prepare='python3 -B vm/lowering/entry-test.py'
        ;;
    *)
        out=build/vm/checker
        books="compiler resources"
        prepare="sh vm/check.sh"
        ;;
esac
mkdir -p "$out"
. compiler/frame.sh
. vm/native/tools.sh
: > "$out/empty"
for book in $books
do
    if [ ! -s "$joint/$book.statements" ] || [ ! -s "$joint/$book.proofs" ]
    then
        echo "Run $prepare to build the certificates." >&2
        exit 1
    fi
done
sh checker/build.sh --program > "$out/checker.core"
sh vm/compile.sh --core < "$out/checker.core" > "$out/checker.vm"
sh vm/build.sh "$host" "$out/checker.vm" "$out/program"

compare_verdict() {
    echo "$1"
    cat structured/prelude/prelude.statements "$2" > "$out/statements"
    cat structured/prelude/prelude.proofs "$3" > "$out/proofs"
    {
        frame_field spec/ground.txt
        frame_field "$out/empty"
        frame_field "$out/statements"
        frame_field "$out/proofs"
        frame_field "$out/empty"
    } > "$out/input"
    build/compiler/checker < "$out/input" > "$out/native"
    sh vm/reference/run.sh "$out/checker.vm" \
        < "$out/input" > "$out/reference" 2> "$out/reference.stats"
    cmp "$out/native" "$out/reference"
    "$out/program" < "$out/input" > "$out/own" 2> "$out/own.stats"
    cmp "$out/native" "$out/own"
    sed "s/^$host /reference /" "$out/own.stats" | cmp - "$out/reference.stats"
    sed 's/^reference //' "$out/reference.stats" > "$out/stats"
    if [ "$fast" = --fast ]
    then
        sh vm/execute.sh "$out/checker.vm" \
            < "$out/input" > "$out/fast" 2> "$out/fast.stats"
        cmp "$out/native" "$out/fast"
        sed 's/^fast //' "$out/fast.stats" | cmp - "$out/stats"
    fi
    case $1 in
        incomplete) grep -q '^rejected' "$out/native" ;;
        *) grep -qx accepted "$out/native" ;;
    esac
    cat "$out/native" "$out/stats"
}

# The default suite also checks a small book with and without its
# final certificate.
if [ -z "$suite" ]
then
    sh structured/compile.sh --check "$out/empty" vm/lowering/pool.statements \
        vm/lowering/pool.structured > "$out/pool.proofs"
    sed '$d' "$out/pool.proofs" > "$out/incomplete.proofs"
    for book in pool incomplete
    do
        compare_verdict "$book" vm/lowering/pool.statements "$out/$book.proofs"
    done
fi
for book in $books
do
    compare_verdict "$book" "$joint/$book.statements" "$joint/$book.proofs"
done
