# Check fixture verdicts from the repository root.
set -eu
export LC_ALL=C

javascript_only=false
if [ "${1-}" = --javascript-only ]; then
    javascript_only=true
    shift
fi
if [ ! -f checker/src/entry.core ] || [ ! -r spec/ground.txt ]; then
    printf '%s\n' 'Run sh checker/test-cases.sh from the root of the repository.' >&2
    exit 2
fi
. checker/verdict.sh
if [ "$#" -eq 0 ]; then
    if "$javascript_only"; then
        set -- spec/example checker-js/cases/*/
    else
        set -- spec/example checker/cases/*/ checker-js/cases/*/
    fi
fi

work=${BOYMOO_SCRATCH:-build/checker/test-cases}
checker=${CHECKER:-build/compiler/checker}
runner=${RUNNER:-build/runner/boymoo-run}
engine=${BOYMOO_ENGINE-}
if ! "$javascript_only"; then
    for executable in "$checker" "$runner"; do
        if [ ! -x "$executable" ]; then
            printf 'Missing test executable %s\n' "$executable" >&2
            exit 2
        fi
    done
fi
export RUNNER="$runner" BOYMOO_GROUND=spec/ground.txt
mkdir -p "$work"
empty=$work/empty
: > "$empty"
if ! "$javascript_only"; then
    . compiler/frame.sh
    frame_field spec/ground.txt > "$work/ground.frame"
fi
printf 'case\tchecker\texpected\tactual\n' > "$work/verdicts.tsv"

expected() {
    if [ "$1" = spec/example ] && [ -d "$1" ]; then
        printf '%s\n' accepted
    else
        [ -f "$1/verdict.txt" ] && awk '
            NR != 1 { exit 1 }
            /^accepted$/ || /^rejected (library|statements|proofs|library-proofs) [1-9][0-9]*$/ ||
            /^provisional skipped (0|[1-9][0-9]*) assumed (0|[1-9][0-9]*) given-definitions (0|[1-9][0-9]*) given-facts (0|[1-9][0-9]*)$/ {
                print
                valid = 1
            }
            END { if (!valid) exit 1 }
        ' "$1/verdict.txt"
    fi
}

check() {
    label=$1
    shift
    if "$@" > "$work/output" 2> "$work/error"; then
        if verdict_matches "$work/expected" "$work/output"; then
            actual=$verdict
        else
            IFS= read -r actual < "$work/output" || actual='missing verdict line'
            if [ "$actual" = "$verdict" ]; then
                actual='malformed verdict line'
            fi
        fi
    else
        actual="execution failed with status $?"
        cat "$work/error" >&2
    fi
    printf '%s\t%s\t%s\t%s\n' "$directory" "$label" "$verdict" "$actual" >> "$work/verdicts.tsv"
    if [ "$actual" != "$verdict" ]; then
        printf '%s (%s) expected [%s], got [%s]\n' "$directory" "$label" "$verdict" "$actual" >&2
        failed=1
    fi
}

failed=0
count=0
for directory do
    directory=${directory%/}
    count=$((count + 1))
    if ! verdict=$(expected "$directory"); then
        printf '%s has no valid verdict file\n' "$directory" >&2
        failed=1
        continue
    fi
    printf '%s\n' "$verdict" > "$work/expected"
    library=$directory/library.txt
    statements=$directory/statements.txt
    proofs=$directory/proofs.txt
    library_proofs=$directory/library-proofs.txt
    [ -f "$library" ] || library=$empty
    [ -f "$statements" ] || statements=$empty
    [ -f "$proofs" ] || proofs=$empty
    [ -f "$library_proofs" ] || library_proofs=$empty

    if ! "$javascript_only"; then
        frame=$work/input.frame
        {
            cat "$work/ground.frame"
            frame_field "$library"
            frame_field "$statements"
            frame_field "$proofs"
            frame_field "$library_proofs"
        } > "$frame"
        check compiled "$checker" < "$frame"
        check reference sh checker/reference.sh "$frame"
    fi
    check javascript sh checker-js/check.sh "$library" "$statements" "$proofs" "$library_proofs" "$engine"
done

if [ "$failed" -ne 0 ]; then
    printf 'Case verdicts failed. See %s/verdicts.tsv\n' "$work" >&2
    exit 1
fi
printf 'All %s cases gave their expected verdicts.\n' "$count"
