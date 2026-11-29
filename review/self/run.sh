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
  make -s -f runner/Makefile
fi

statements=build/checker/checker.statements
library=build/checker/library.statements

# The library's proofs: those of the checker's library, the lines of ACL2's
# library that the checker calls, read as statements.
mkdir -p "$out/library"
python3 -B checker/skips.py "$out/empty" "$library" > "$out/library/all-skips.proofs"
python3 -B review/self/pilot.py "$library" "$out/library/all-skips.proofs" "$out/library"
library_proofs=$out/library/checker.proofs

python3 -B checker/skips.py "$library" "$statements" > "$out/all-skips.proofs"
python3 -B review/self/pilot.py "$statements" "$out/all-skips.proofs" "$out"
python3 -B review/self/pilot.py "$statements" "$out/all-skips.proofs" "$out" logical

# A checker reads the library's proofs first, so the proofs leave out each
# helper entry that those already hold (forms/forms.sh repeats).
for stem in checker logical
do
  sh forms/forms.sh -p "$library" -p "$statements" repeats -k "$library_proofs" \
    "$out/$stem.proofs" > "$out/$stem.proofs.tmp"
  mv "$out/$stem.proofs.tmp" "$out/$stem.proofs"
done

# Time both checker commands with the build in place.
check_pair() {
    label=$1
    input=$2
    proofs=$3
    status=0
    {
        time -p sh checker-js/check.sh "$library" "$input" "$proofs" "$library_proofs" node \
            > "$out/$label.javascript.verdict"
    } 2> "$out/$label.javascript.time" || status=1
    {
        time -p env RUNNER=build/runner/boymoo-run \
            sh checker/check.sh "$library" "$input" "$proofs" "$library_proofs" \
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
# The number of forms of a text of skip entries (forms/forms.sh count).
count=$(sh forms/forms.sh -p "$library" -p "$statements" count "$out/all-skips.proofs")
library_count=$(sh forms/forms.sh -p "$library" count "$out/library/all-skips.proofs")
printf 'Recursive entries proved: %s, and %s of the library\nSkips left: 0\n' "$count" "$library_count"
