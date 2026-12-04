#!/bin/sh
# The checker of spec/logic.md, run on the reference runner.  From the root
# of the repository:
#
#     sh checker/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS [LIBRARY-PROOFS]
#
# Each argument is a file, which may be empty. The fourth input defaults
# to empty. The first output line is the verdict of spec/formats.md,
# section 9. A second line may explain a rejection. The exit status is 0
# when the checker gave a verdict, and otherwise that of the step that
# failed.
#
# It builds what it needs: the runner, with runner/Makefile, and the
# checker, with checker/build.sh, which needs ACL2.  Then it writes the
# bytes of spec/ground.txt and of the four inputs as five strings in the
# text of spec/formats.md, section 2, and has the runner compute the
# checker's function CHECK-FOUR on them from the checker's program text,
# after that of the ground theory and of the checker's library, with the
# runner's prelude (-j), which computes length and char itself.
#
# With RUNNER set in the environment, it uses that runner. BOYMOO_GROUND
# names the startup source, which defaults to spec/ground.txt.
#
# Under the commit suite (suite/README.md), which sets BOYMOO_SUITE, the
# suite builds the runner and the checker first, so this script runs
# neither make nor checker/build.sh's build, and writes its temporary
# files under BOYMOO_SCRATCH in place of build/checker.

audit=
if [ "${1-}" = --startup-audit ]; then
    audit=$1
    shift
fi
if [ $# -ne 3 ] && [ $# -ne 4 ]; then
    echo 'usage: sh checker/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS [LIBRARY-PROOFS]' >&2
    exit 2
fi
for f do
    if [ ! -f "$f" ]; then
        echo "checker/check.sh: no file $f" >&2
        exit 2
    fi
done

if [ -z "$RUNNER" ]; then
    RUNNER=build/runner/boymoo-run
    if [ -z "${BOYMOO_SUITE-}" ]
    then
      make -s -f runner/Makefile > /dev/null || exit 2
    fi
fi
sh checker/build.sh || exit 2

tmp=build/checker/tmp.$$
if [ -n "${BOYMOO_SUITE-}" ] && [ -n "${BOYMOO_SCRATCH-}" ]
then
  tmp=${BOYMOO_SCRATCH%/}/check.$$
fi
mkdir -p "$tmp" || exit 2
trap 'rm -rf "$tmp"' 0
. checker/quote.sh
quote "${BOYMOO_GROUND:-spec/ground.txt}" > "$tmp/ground"
quote "$1" > "$tmp/library"
quote "$2" > "$tmp/statements"
quote "$3" > "$tmp/proofs"
library_proofs=
if [ $# -eq 4 ]; then
    library_proofs=$tmp/library-proofs
    quote "$4" > "$library_proofs"
fi
run_check "$tmp/ground" "$tmp/library" "$tmp/statements" "$tmp/proofs" \
    "$library_proofs" "$audit" > "$tmp/out"
status=$?
sed '2{/^$/d;}' "$tmp/out"
exit $status
