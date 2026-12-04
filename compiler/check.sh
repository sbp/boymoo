#!/bin/sh
# The checker of spec/logic.md, compiled by the compiler of
# compiler/README.md and run as an executable.  From the root of the
# repository:
#
#     sh compiler/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS [LIBRARY-PROOFS]
#
# The arguments are those of checker/check.sh: each is a file, which may be
# empty, and the fourth input defaults to empty. The output is the verdict
# line of spec/formats.md, section 9, alone, with no line explaining a
# rejection. The exit status is 0 when the checker gave a verdict, and
# otherwise that of the step that failed. A file of 2^32 bytes or more
# cannot be given to the checker: it then writes `invalid checker input
# frame`.
#
# It needs the compiled checker, build/compiler/checker, which
# sh compiler/build-checker.sh writes. BOYMOO_GROUND selects the startup
# source, with spec/ground.txt as the default. The script writes the
# startup source and the four inputs as fields of the checker's standard
# input (compiler/frame.sh). A startup audit begins with a mode field.

audit=
if [ "${1-}" = --startup-audit ]; then
    audit=1
    shift
fi
if [ $# -ne 3 ] && [ $# -ne 4 ]; then
    echo "usage: sh compiler/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS [LIBRARY-PROOFS]" >&2
    exit 2
fi
for f do
    if [ ! -f "$f" ]; then
        echo "compiler/check.sh: no file $f" >&2
        exit 2
    fi
done
if [ ! -x build/compiler/checker ]; then
    echo "compiler/check.sh: run sh compiler/build-checker.sh first" >&2
    exit 2
fi
ground=${BOYMOO_GROUND:-spec/ground.txt}
if [ ! -f "$ground" ]; then
    echo "compiler/check.sh: no file $ground" >&2
    exit 2
fi

export LC_ALL=C
. compiler/frame.sh
{
    if [ -n "$audit" ]; then
        frame_startup_audit
    fi
    frame_field "$ground"
    frame_field "$1"
    frame_field "$2"
    frame_field "$3"
    if [ $# -eq 4 ]; then frame_field "$4"; else printf '\000\000\000\000'; fi
} | build/compiler/checker
