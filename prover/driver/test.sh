#!/bin/sh
# Judge the prover's proof files with both checkers.  From the root of the
# repository, after sh compiler/build-prover.sh and
# sh compiler/build-checker.sh:
#
#     sh prover/driver/test.sh [--sets A,B] [--record] [--row N] [TABLE]
#
# TABLE (prover/driver/expected.tsv if none is named) has a line of headings and
# then a line for each input: the input, the number of its obligations that the
# prover proves, the number of its obligations, and the verdict, with tabs
# between. An input is spec/example, "library form NAME" (the startup
# event that declares NAME), or an exported book. The checkers replay a
# startup event with its preceding startup declarations in startup audit
# mode. They install the full startup library before an exported book.
# For each input the compiled driver (prover/driver/prove.sh), with the sets
# named by --sets (all eleven if none are), writes a proof file; the checker in
# ACL2 Core, compiled (compiler/check.sh), and the JavaScript checker
# (checker-js/check.sh) judge it; and the two must give the same verdict, which
# with the two counts must be the table's. The number of obligations is the
# number the compiled checker counts in the proof file that the driver
# writes with no rank tried (--ranks 0), after accounting for the preceding
# startup obligations in audit mode. With --record nothing is compared with the
# table: its first column is read, and the table that was observed is printed.
# With --row N only the Nth input of the table is tested, the inputs being
# independent of each other, so that the rows of one table can be tested at
# once by separate runs.
# Its working files, and the table observed for the driver's own table, go
# to build/prover/driver/, or to BOYMOO_SCRATCH when that is set.

set -eu
export LC_ALL=C

work=build/prover/driver
exported=build/export
expected=prover/driver/expected.tsv
sets=T1,H4,H3,B2,T3,B1,T2,T4,L1,H2,H1
record=0
row=
tab=$(printf '\t')

fail() {
  printf 'prover/driver/test.sh: %s\n' "$*" >&2
  exit 1
}

usage() {
  printf '%s\n' 'usage: sh prover/driver/test.sh [--sets A,B] [--record] [--row N] [TABLE]' >&2
  exit 2
}

while [ "$#" -gt 0 ]
do
  case $1 in
    --sets)
      [ "$#" -ge 2 ] || usage
      sets=$2
      shift 2 ;;
    --record)
      record=1
      shift ;;
    --row)
      [ "$#" -ge 2 ] || usage
      case $2 in
        ''|0*|*[!0-9]*)
          usage ;;
      esac
      row=$2
      shift 2 ;;
    -*)
      usage ;;
    *)
      break ;;
  esac
done
[ "$#" -le 1 ] || usage
[ "$#" -eq 0 ] || expected=$1
[ -f "$expected" ] || fail "no table $expected"
[ -x build/compiler/prover ] || fail 'no build/compiler/prover: run sh compiler/build-prover.sh first'
[ -x build/compiler/checker ] || fail 'no build/compiler/checker: run sh compiler/build-checker.sh first'

if [ -n "${BOYMOO_SCRATCH-}" ]
then
  work=${BOYMOO_SCRATCH%/}
fi
mkdir -p "$work"
scratch=$work/test.$$
mkdir "$scratch"
trap 'rm -rf "$scratch"' 0
trap 'exit 1' HUP INT TERM

: > "$scratch/empty"
# The measures of the startup library, as aids (measure F M REL "default").
measures=build/termination/library.measures
if grep -q "^library form " "$expected"
then
  [ -f "$measures" ] ||
    fail "no $measures: run sh review/termination/run.sh first"
fi

case_inputs() {
  audit_library=
  case $1 in
    spec/example)
      library=$scratch/empty
      statements=spec/example/statements.txt
      aids=$scratch/empty ;;
    'library form '*)
      target=${1#library form }
      library=$scratch/prefix
      statements=$scratch/statement
      audit_library=$scratch/audit-library
      aids=$measures
      python3 -B - "$target" "$exported/library.statements" \
        "$library" "$statements" <<'PY' ||
from pathlib import Path
import sys

sys.path.insert(0, "checks")
import reader

target = sys.argv[1].encode("ascii")
source, prefix, statement = map(Path, sys.argv[2:])
packages = reader.packages_of(Path("spec/ground.txt").read_bytes())
forms = reader.forms(source.read_bytes(), packages)

def names(form):
    kind, data = reader.semantic(form, packages)
    if kind == b"define":
        return [definition[0] for definition in data[1:]]
    if kind == b"constrain":
        signatures, formulas = data
        return [row[0] for row in signatures + (formulas if isinstance(formulas, list) else [])]
    if kind in (b"theorem", b"axiom"):
        return [data[0]]
    return []

number = int(target) if target.isdigit() else None
for i, form in enumerate(forms, 1):
    declared = names(form)
    if declared and (i == number or any(reader.write(name) == target for name in declared)):
        break
else:
    raise SystemExit(f"No startup event declares {target.decode('ascii')}.")

prefix.write_bytes(reader.canonical(forms[:i - 1]))
statement.write_bytes(reader.canonical([form]))
PY
        fail "could not prepare startup proof case $target"
      cat "$library" "$statements" > "$audit_library" ;;
    *)
      library=$exported/library.statements
      statements=$exported/books/$1.statements
      aids=$exported/books/$1.aids ;;
  esac
}

check_case() {
  checker=$1
  certificate=$2
  shift 2
  if [ -n "$audit_library" ]
  then
    cat "$scratch/prefix.skips" "$certificate" > "$scratch/audit.proofs"
    sh "$checker" --startup-audit "$audit_library" "$scratch/empty" \
      "$scratch/empty" "$scratch/audit.proofs" "$@"
  else
    sh "$checker" "$scratch/empty" "$statements" "$certificate" "$@"
  fi
}

# Count the newly skipped or given obligations in the compiled checker
# verdicts. Both checkers must give the same verdict on the generated proof.
observed_result() {
  awk -v prefix="$prefix_verdict" '
    function unproved(verdict, words) {
      if (verdict == "accepted")
        return 0
      if (verdict ~ /^provisional skipped [0-9]+ assumed [0-9]+ given-definitions [0-9]+ given-facts [0-9]+$/) {
        split(verdict, words, " ")
        return words[3] + words[7] + words[9]
      }
      return -1
    }
    FNR == 1 {
      line[++files] = $0
    }
    END {
      if (files != 3 || line[2] != line[3])
        exit 1
      before = unproved(prefix)
      obligations = unproved(line[1]) - before
      left = unproved(line[2]) - before
      if (before < 0 || obligations < 0 || left < 0 || left > obligations)
        exit 1
      printf "%d\t%d\t%s\n", obligations - left, obligations, line[2]
    }' "$scratch/count" "$scratch/core" "$scratch/second"
}

{
  IFS= read -r header
  printf '%s\n' "$header" > "$scratch/results.tsv"
  n=0
  while IFS="$tab" read -r input proved obligations verdict
  do
    n=$((n + 1))
    if [ -n "$row" ] && [ "$n" -ne "$row" ]
    then
      continue
    fi
    case_inputs "$input"
    BOYMOO_GROUND=spec/ground.txt
    export BOYMOO_GROUND
    prefix_verdict=accepted
    if [ -n "$audit_library" ]
    then
      sh forms/forms.sh skips "$library" > "$scratch/prefix.skips" ||
        fail "could not list the preceding obligations of $input"
      sh compiler/check.sh --startup-audit "$library" "$scratch/empty" \
        "$scratch/empty" "$scratch/prefix.skips" > "$scratch/prefix.verdict" ||
        fail "compiled checker failed on the preceding obligations of $input"
      prefix_verdict=$(sed -n 1p "$scratch/prefix.verdict")
    elif [ -s "$library" ]
    then
      { cat spec/ground.txt && printf '\n' && cat "$library"; } > "$scratch/startup"
      BOYMOO_GROUND=$scratch/startup
    fi
    sh prover/driver/prove.sh --sets "$sets" "$library" "$statements" "$aids" > "$scratch/proofs" ||
      fail "could not prove $input"
    sh prover/driver/prove.sh --sets "$sets" --ranks 0 "$library" "$statements" "$aids" > "$scratch/skips" ||
      fail "could not write the skip entries of $input"
    check_case compiler/check.sh "$scratch/skips" > "$scratch/count" ||
      fail "compiled checker failed on the skip entries of $input"
    check_case compiler/check.sh "$scratch/proofs" > "$scratch/core" ||
      fail "compiled checker failed on $input"
    NODE_OPTIONS="${NODE_OPTIONS:+$NODE_OPTIONS }--max-old-space-size=704" \
      check_case checker-js/check.sh "$scratch/proofs" node > "$scratch/second" ||
      fail "JavaScript checker failed on $input"
    if ! observed=$(observed_result)
    then
      cat "$scratch/count" "$scratch/core" "$scratch/second" >&2
      fail "could not confirm the verdict for $input"
    fi
    [ "$record" -eq 1 ] || [ "$observed" = "$proved$tab$obligations$tab$verdict" ] ||
      fail "$input gave $observed"
    printf '%s\t%s\n' "$input" "$observed" >> "$scratch/results.tsv"
  done
  if [ -n "$row" ] && [ "$n" -lt "$row" ]
  then
    fail "$expected has no row $row"
  fi
} < "$expected"
cat "$scratch/results.tsv"
if [ "$record" -eq 0 ]
then
  if [ -n "$row" ]
  then
    printf 'All tests of %s, row %s, passed.\n' "$expected" "$row"
  elif [ "$expected" = prover/driver/expected.tsv ]
  then
    mv "$scratch/results.tsv" "$work/test.tsv"
    printf '%s\n' 'All driver tests passed.'
  else
    printf 'All tests of %s passed.\n' "$expected"
  fi
fi
