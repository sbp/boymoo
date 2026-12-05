# Check skip certificates for exported books from the repository root.
# Run sh checker/test-books.sh BOOK... after building the checker and forms
# tool and exporting the startup library and the named books.
# Use -r to run the checker source on the reference runner as well.
set -eu
export LC_ALL=C BOYMOO_GROUND=spec/ground.txt

with_runner=false
if [ "${1-}" = -r ]; then
    with_runner=true
    shift
fi
if [ "$#" -eq 0 ] || [ ! -f checker/src/entry.core ]; then
    printf '%s\n' 'Usage from the repository root: sh checker/test-books.sh [-r] BOOK...' >&2
    exit 2
fi
. checker/verdict.sh

work=${BOYMOO_SCRATCH:-build/checker/test-books}
checker=${CHECKER:-build/compiler/checker}
runner=${RUNNER:-build/runner/boymoo-run}
engine=${BOYMOO_ENGINE:-node}
case ${engine##*/} in
    node|node[0-9]*) writer_node=$engine ;;
    *) writer_node=node ;;
esac
library=build/export/library.statements
if [ ! -r "$library" ] || [ ! -x "$checker" ]; then
    printf 'The book test needs %s and %s.\n' "$library" "$checker" >&2
    exit 2
fi
if "$with_runner" && [ ! -x "$runner" ]; then
    printf 'The book test needs %s.\n' "$runner" >&2
    exit 2
fi
export RUNNER="$runner"
mkdir -p "$work/books"
empty=$work/empty
: > "$empty"
printf '%s\n' "$@" > "$work/books.list"

# Read the startup library once when writing the Python certificates.
index=0
failed=0
set --
while IFS= read -r book; do
    index=$((index + 1))
    statements=build/export/books/$book.statements
    if [ -f "$statements" ]; then
        set -- "$@" "$statements" "$work/books/$index.py"
    else
        printf '%s has no exported statements.\n' "$book" >&2
        failed=1
    fi
done < "$work/books.list"
if [ "$#" -eq 0 ]; then
    exit 1
fi
python3 -B checker/skips.py "$library" "$@"

# Derive the four verdict counts from the distinct statements and the
# obligations of spec/formats.md. The audit library's proofs are empty.
python3 -B - "$library" "$work" <<'PY'
from pathlib import Path
import sys

sys.path.insert(0, "checker")
from skips import distinct_statements, has_obligations, read, reader, upgrades_of

ground = read("spec/ground.txt")
packages = reader.packages_of(ground)
upgrades = upgrades_of(ground, packages)
library = read(sys.argv[1])
library_events = tuple(distinct_statements((), packages, library))
given_definitions = sum(has_obligations(word, data, upgrades)
                        for word, data in library_events if word != b"theorem")
given_facts = sum(word in (b"theorem", b"axiom") for word, _ in library_events)
seen = {reader.canonical([form]) for form in reader.forms(library, packages)}

work = Path(sys.argv[2])
for index, book in enumerate((work / "books.list").read_text().splitlines(), 1):
    statements = Path("build/export/books") / (book + ".statements")
    if not statements.is_file():
        continue
    scope = {name: [hidden, imports] for name, (hidden, imports) in packages.items()}
    events = tuple(distinct_statements(seen, scope, statements.read_bytes()))
    skipped = sum(has_obligations(word, data, upgrades) for word, data in events)
    assumed = sum(word == b"axiom" for word, _ in events)
    if skipped or assumed or given_definitions or given_facts:
        verdict = ("provisional skipped {} assumed {} given-definitions {} given-facts {}"
                   .format(skipped, assumed, given_definitions, given_facts))
    else:
        verdict = "accepted"
    (work / "books" / (str(index) + ".expected")).write_text(verdict + "\n")
PY

. compiler/frame.sh
{
    frame_startup_audit
    frame_field spec/ground.txt
    frame_field "$library"
} > "$work/startup.frame"
printf 'book\tchecker\texpected\tactual\n' > "$work/verdicts.tsv"

check_verdict() {
    kind=$1
    shift
    if "$@" > "$result.$kind" 2> "$result.$kind.err"; then
        if verdict_matches "$result.expected" "$result.$kind"; then
            actual=$expected
        else
            IFS= read -r actual < "$result.$kind" || actual='missing verdict line'
            if [ "$actual" = "$expected" ]; then
                actual='malformed verdict line'
            fi
        fi
    else
        actual="execution failed with status $?"
        cat "$result.$kind.err" >&2
    fi
    printf '%s\t%s\t%s\t%s\n' "$book" "$kind" "$expected" "$actual" >> "$work/verdicts.tsv"
    if [ "$actual" != "$expected" ]; then
        printf '%s (%s) expected [%s], got [%s]\n' "$book" "$kind" "$expected" "$actual" >&2
        failed=1
    fi
}

index=0
while IFS= read -r book <&3; do
    index=$((index + 1))
    statements=build/export/books/$book.statements
    [ -f "$statements" ] || continue
    result=$work/books/$index
    expected=$(cat "$result.expected")

    if ! "$writer_node" --max-old-space-size=2048 checker-js/skips.js "$library" "$statements" > "$result.js" ||
       ! BOYMOO_SCRATCH="$work/forms" sh forms/forms.sh skips -k "$library" "$statements" > "$result.forms" ||
       ! cmp -s "$result.py" "$result.js" || ! cmp -s "$result.py" "$result.forms"; then
        printf '%s: the three skip writers disagree.\n' "$book" >&2
        failed=1
    fi

    {
        cat "$work/startup.frame"
        frame_field "$statements"
        frame_field "$result.py"
        frame_size 0
    } > "$work/book.frame"
    check_verdict compiled "$checker" < "$work/book.frame"
    if "$with_runner"; then
        check_verdict reference sh checker/reference.sh "$work/book.frame"
    fi
    check_verdict javascript sh checker-js/check.sh --startup-audit \
        "$library" "$statements" "$result.py" "$empty" "$engine"
done 3< "$work/books.list"

if [ "$failed" -ne 0 ]; then
    printf 'Book tests failed. See %s/verdicts.tsv.\n' "$work" >&2
    exit 1
fi
printf 'The skip writers agree and every checker gave the expected verdict on all %s books.\n' "$index"
