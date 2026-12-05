set -eu

usage() {
    printf '%s\n' 'Usage: sh checker-js/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS [ENGINE]' \
        '       sh checker-js/check.sh [--startup-audit] LIBRARY STATEMENTS PROOFS LIBRARY-PROOFS ENGINE' >&2
    exit 2
}

audit=
if [ "${1-}" = --startup-audit ]; then
    audit=$1
    shift
fi
[ "$#" -ge 3 ] && [ "$#" -le 5 ] || usage
if [ "$#" -eq 5 ]; then
    library_proofs=$4
    engine=$5
else
    library_proofs=
    engine=${4:-}
fi
engine=${engine:-${BOYMOO_ENGINE:-}}
if [ -z "$engine" ]; then
    for candidate in node duk qjs jsc; do
        if engine=$(command -v "$candidate"); then
            break
        fi
    done
fi
if [ -z "$engine" ]; then
    printf '%s\n' 'No JavaScript engine found on PATH' >&2
    exit 2
fi
ground=${BOYMOO_GROUND:-spec/ground.txt}
here=$(dirname "$0")
case ${engine##*/} in
    node|node[0-9]*) exec "$engine" --max-old-space-size=2048 "$here/check-node.js" ${audit:+"$audit"} "$1" "$2" "$3" ${library_proofs:+"$library_proofs"} ;;
    jsc|jsc[0-9]*) exec "$engine" "$here/check.js" "$here/check-jsc.js" -- ${audit:+"$audit"} "$ground" "$1" "$2" "$3" ${library_proofs:+"$library_proofs"} ;;
esac

export LC_ALL=C
work=${BOYMOO_SCRATCH:-build/checker-js}
mkdir -p "$work"
scratch=$(mktemp -d "$work/input.XXXXXX")
trap 'rm -rf "$scratch"' 0
trap 'exit 2' HUP INT TERM
{
    printf '%s\n' 'var boymooInputs = [];'
    for source in "$ground" "$1" "$2" "$3" ${library_proofs:+"$library_proofs"}; do
        od -A n -t x1 -v < "$source" > "$scratch/bytes"
        awk -f "$here/encode.awk" "$scratch/bytes"
    done
} > "$scratch/inputs.js"
if [ -n "$audit" ]; then
    printf '%s\n' 'boymooInputs[5] = true;' >> "$scratch/inputs.js"
fi
cat "$here/check.js" "$scratch/inputs.js" "$here/check-shell.js" > "$scratch/run.js"
"$engine" "$scratch/run.js"
