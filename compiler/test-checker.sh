# Check the compiled checker on the example, fixture cases and exported books.
# The optional argument selects how many books also run on the reference
# runner, in manifest order. The default is 20.
set -eu

usage() {
    printf '%s\n' 'Usage: sh compiler/test-checker.sh [BOOK-REFERENCES | all]' >&2
    exit 2
}
[ "$#" -le 1 ] || usage
references=${1:-20}
case $references in
    all) ;;
    *[!0-9]*) usage ;;
esac

runner=${RUNNER:-build/runner/boymoo-run}
if [ ! -x "$runner" ]; then
    printf 'compiler/test-checker.sh requires %s\n' "$runner" >&2
    exit 2
fi
work=${BOYMOO_SCRATCH:-build/compiler/checker-test}
sh compiler/build-checker.sh
BOYMOO_SCRATCH="$work/cases" sh checker/test-cases.sh

books=$(awk '{ sub(/#.*/, ""); if (NF) print $1 }' export/books.txt)
if [ "$references" = all ]; then
    set -- $books
    BOYMOO_SCRATCH="$work/books" sh checker/test-books.sh -r "$@"
else
    paired=$(printf '%s\n' "$books" | awk -v n="$references" 'NR <= n')
    remaining=$(printf '%s\n' "$books" | awk -v n="$references" 'NR > n')
    if [ -n "$paired" ]; then
        set -- $paired
        BOYMOO_SCRATCH="$work/books-reference" sh checker/test-books.sh -r "$@"
    fi
    if [ -n "$remaining" ]; then
        set -- $remaining
        BOYMOO_SCRATCH="$work/books" sh checker/test-books.sh "$@"
    fi
fi
