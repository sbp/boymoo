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
# BOYMOO_COMPILER_WORLD names a native startup source for the input.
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
. compiler/target.sh
world=${BOYMOO_COMPILER_WORLD-}
if [ -z "$world" ]; then
    world="$dir/startup.lisp"
    compiler_world_text > "$world"
fi
{
    printf '(BOYMOO-COMPILER::COMPILE-TEXT-IN-WORLD '
    quote "$world"
    printf ' '
    quote "$1"
    printf ')\n'
} > "$dir/input.term"

"$runner" ${verbose:+"$verbose"} -j ${limit:+-m "$limit"} -w bootstrap/startup-library.lisp \
    -p build/compiler/compiler.statements build/compiler/compiler.program \
    < "$dir/input.term" > "$dir/output.string"

. compiler/decode.sh
decode_string "$dir/output.string"
