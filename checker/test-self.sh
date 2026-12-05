# Check closure and a skip certificate for the checker's own ACL2 Core sources.
# Run sh checker/test-self.sh from the repository root after building the
# checker, its reference runner and the forms tool and exporting the library.
set -eu
export LC_ALL=C BOYMOO_GROUND=spec/ground.txt

if [ "$#" -ne 0 ] || [ ! -f checker/src/entry.core ]; then
    printf '%s\n' 'Usage from the repository root: sh checker/test-self.sh' >&2
    exit 2
fi
. checker/verdict.sh
work=${BOYMOO_SCRATCH:-build/checker/test-self}
checker=${CHECKER:-build/compiler/checker}
runner=${RUNNER:-build/runner/boymoo-run}
startup=build/export/library.statements
if [ ! -r "$startup" ] || [ ! -x "$checker" ] || [ ! -x "$runner" ]; then
    printf 'The self test needs %s, %s and %s.\n' "$startup" "$checker" "$runner" >&2
    exit 2
fi
export RUNNER="$runner"
mkdir -p "$work"
statements=$work/checker.statements
library=$work/library.statements
proofs=$work/checker.proofs
empty=$work/empty
: > "$empty"

# Project the program to a statement document. Local proof support and
# native proof hints belong to the program text (spec/formats.md).
sources=$(sh checker/build.sh --sources)
python3 -B - $sources > "$statements" <<'PY'
from pathlib import Path
import sys

sys.path.insert(0, "checks")
import reader

xargs = reader.symbol(b"ACL2", b"XARGS")
hints = reader.keyword(b"HINTS")

def statement_definition(arguments):
    name, formals, *declarations, body = arguments
    return [name, formals, *map(statement_declaration, declarations), body]

def statement_declaration(declaration):
    clauses = [declaration[0]]
    for clause in declaration[1:]:
        if clause[0] == xargs:
            options = [item for pair in zip(clause[1::2], clause[2::2])
                       if pair[0] != hints for item in pair]
            clauses.append([xargs, *options])
        else:
            clauses.append(clause)
    return clauses

packages = reader.packages_of(Path("spec/ground.txt").read_bytes())
for source in map(Path, sys.argv[1:]):
    text = source.read_bytes()
    for word, args in reader.forms(text, packages):
        if word in (b"local", b"in-theory"):
            continue
        if word == b"defun":
            args = statement_definition(args)
        elif word == b"mutual-recursion":
            args = [[event[0], *statement_definition(event[1:])] for event in args]
        sys.stdout.buffer.write(reader.canonical([(word, args)]))
PY

# Select the startup definitions that the checker calls, then check closure
# and supply that library in a startup audit with its obligations given.
BOYMOO_SCRATCH="$work/forms" sh forms/forms.sh reach -k spec/ground.txt \
    -k "$statements" -c "$statements" "$startup" > "$library"
python3 -B checker/closed.py spec/ground.txt "$library" "$statements"
python3 -B checker/skips.py "$library" "$statements" > "$proofs"
python3 -B checker/skips.py "$empty" "$library" > "$work/library.skips"
skipped=$(awk 'END { print NR }' "$proofs")
given=$(awk 'END { print NR }' "$work/library.skips")
if [ "$skipped" -eq 0 ] && [ "$given" -eq 0 ]; then
    expected=accepted
else
    expected="provisional skipped $skipped assumed 0 given-definitions $given given-facts 0"
fi
printf '%s\n' "$expected" > "$work/expected"

. compiler/frame.sh
{
    frame_startup_audit
    frame_field spec/ground.txt
    frame_field "$library"
    frame_field "$statements"
    frame_field "$proofs"
    frame_size 0
} > "$work/self.frame"
printf 'checker\texpected\tactual\n' > "$work/verdicts.tsv"
failed=0
check_verdict() {
    kind=$1
    shift
    if "$@" > "$work/$kind.out" 2> "$work/$kind.err"; then
        if verdict_matches "$work/expected" "$work/$kind.out"; then
            actual=$expected
        else
            IFS= read -r actual < "$work/$kind.out" || actual='missing verdict line'
            if [ "$actual" = "$expected" ]; then
                actual='malformed verdict line'
            fi
        fi
    else
        actual="execution failed with status $?"
        cat "$work/$kind.err" >&2
    fi
    printf '%s\t%s\t%s\n' "$kind" "$expected" "$actual" >> "$work/verdicts.tsv"
    if [ "$actual" = "$expected" ]; then
        printf '%s: %s\n' "$kind" "$actual"
    else
        printf '%s expected [%s], got [%s]\n' "$kind" "$expected" "$actual" >&2
        failed=1
    fi
}
check_verdict compiled "$checker" < "$work/self.frame"
check_verdict reference sh checker/reference.sh "$work/self.frame"
check_verdict javascript sh checker-js/check.sh --startup-audit \
    "$library" "$statements" "$proofs" "$empty" node
if [ "$failed" -ne 0 ]; then
    exit 1
fi
printf '%s\n' 'Checker closure and provisional self-check passed.'
