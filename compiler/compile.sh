#!/bin/sh
# Compiles an input with the many-pass compiler on the reference runner,
# with its prelude, and writes the executable to standard output. From the
# root of the repository, after sh compiler/build.sh:
#
#     sh compiler/compile.sh [-v] [-m MEGABYTES] INPUT > EXECUTABLE
#
# With -v the runner also prints its time and peak of memory. With -m the
# runner holds at most MEGABYTES megabytes (runner/README.md); without it,
# the runner's own default applies. With RUNNER set in the environment, it
# uses that runner in place of build/runner/boymoo-run. It keeps its
# temporary files in a new directory under build/compiler, or under
# BOYMOO_SCRATCH if that is set.
set -eu
export LC_ALL=C

runner=${RUNNER:-build/runner/boymoo-run}

verbose=
limit=
while [ "$#" -gt 1 ]; do
    case $1 in
        -v) verbose=-v; shift ;;
        -m) limit=$2; shift 2 ;;
        *) break ;;
    esac
done
if [ "$#" -ne 1 ] || [ ! -r "$1" ]; then
    echo 'Usage: sh compiler/compile.sh [-v] [-m MEGABYTES] INPUT' >&2
    exit 2
fi

work=${BOYMOO_SCRATCH:-build/compiler}
mkdir -p "$work"
dir=$(mktemp -d "${work%/}/compile.XXXXXX")
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM

. checker/quote.sh
{
    printf '(BOYMOO-COMPILER::COMPILE-TEXT '
    quote "$1"
    printf ')\n'
} > "$dir/input.term"

"$runner" ${verbose:+"$verbose"} -j ${limit:+-m "$limit"} -p spec/ground.txt \
    -p build/compiler/compiler.statements build/compiler/ground.program \
    build/compiler/library.statements build/compiler/compiler.program \
    < "$dir/input.term" > "$dir/output.string"

. compiler/decode.sh
decode_string "$dir/output.string"
