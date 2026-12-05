# Interpret a checker frame on the reference runner from the repository root.
set -eu
export LC_ALL=C

if [ "$#" -ne 1 ] || [ ! -f "$1" ] || [ ! -r "$1" ]; then
    printf '%s\n' 'Usage: sh checker/reference.sh FRAME' >&2
    exit 2
fi

frame=$1
runner=${RUNNER:-build/runner/boymoo-run}
memory=${RUNNER_MEGABYTES:-3072}
. compiler/target.sh
sources=$(sh checker/build.sh --sources)
set -- $sources
package=$1
shift

quote_frame() {
    printf '(BOYMOO-CHECKER::MAIN '
    quote "$frame" && printf ')\n'
}

line=$(quote_frame | "$runner" -j -m "$memory" -p "$package" "$@")
newline='
'
case $line in
    '"'*"$newline"'"')
        line=${line#'"'}
        printf '%s' "${line%'"'}" ;;
    *)
        printf '%s\n' 'checker/reference.sh: the runner did not return a verdict string' >&2
        exit 1 ;;
esac
