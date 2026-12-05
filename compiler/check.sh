# Run the compiled checker from the repository root.
#
#     sh compiler/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS [LIBRARY-PROOFS]
#
# Each input is a file, which may be empty. The fourth input defaults to
# empty. The executable writes the verdict line of spec/formats.md, section
# 9. An invalid frame produces `invalid checker input frame`.
#
# Use sh compiler/build-checker.sh to build the executable. BOYMOO_GROUND
# selects the ground theory and defaults to spec/ground.txt. The script
# writes the ground theory and four inputs as the fields of the checker
# frame (compiler/frame.sh). A startup audit begins with a mode field.
set -eu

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
