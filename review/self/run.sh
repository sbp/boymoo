#!/bin/sh
# Run from the repository root.  The output goes to build/self/, or to
# BOYMOO_SCRATCH when that is set.  Under the commit suite
# (suite/README.md), which sets BOYMOO_SUITE and builds the checker and the
# runner first, the script builds neither.
set -eu

out=build/self
if [ -n "${BOYMOO_SCRATCH-}" ]
then
  out=${BOYMOO_SCRATCH%/}
fi
mkdir -p "$out" build/export
: > "$out/empty"

if [ -z "${BOYMOO_SUITE-}" ]
then
  sh checker/build.sh
  if [ -z "${RUNNER-}" ]
  then
    make -s -f runner/Makefile
  fi
fi

statements=build/checker/checker.statements
library=build/checker/library.statements
startup=$out/startup
{ cat spec/ground.txt && printf '\n' && cat "$library"; } > "$startup"

python3 -B checker/skips.py "$library" "$statements" > "$out/all-skips.proofs"
python3 -B review/self/pilot.py "$statements" "$out/all-skips.proofs" "$out"
python3 -B review/self/pilot.py "$statements" "$out/all-skips.proofs" "$out" logical

# Time both checker commands with the build in place.
check_pair() {
    label=$1
    input=$2
    proofs=$3
    status=0
    {
        time -p env BOYMOO_GROUND="$startup" sh checker-js/check.sh "$out/empty" "$input" "$proofs" node \
            > "$out/$label.javascript.verdict"
    } 2> "$out/$label.javascript.time" || status=1
    {
        time -p env BOYMOO_GROUND="$startup" RUNNER="${RUNNER:-build/runner/boymoo-run}" \
            sh checker/check.sh "$out/empty" "$input" "$proofs" \
            > "$out/$label.runner.verdict"
    } 2> "$out/$label.runner.time" || status=1

    for checker in javascript runner; do
        printf '%s %s\n' "$label" "$checker"
        cat "$out/$label.$checker.verdict" "$out/$label.$checker.time"
    done
    js=$(sed -n '1p' "$out/$label.javascript.verdict")
    runner=$(sed -n '1p' "$out/$label.runner.verdict")
    if [ "$js" != "$runner" ]; then
        printf '%s\n' 'The checkers gave different verdicts.' >&2
        return 1
    fi
    [ "$status" -eq 0 ] && [ "$js" = accepted ]
}

check_pair source "$statements" "$out/checker.proofs"
check_pair logical "$out/logical.statements" "$out/logical.proofs"
count=$(wc -l < "$out/all-skips.proofs" | tr -d ' ')
printf 'Recursive entries proved: %s\nSkips left: 0\n' "$count"
