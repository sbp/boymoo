#!/bin/sh
# Check the prover's certificates with the compiled checker, the reference
# runner and the JavaScript checker. Run from the repository root.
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
# named by --sets (all eleven if none are), writes a certificate. The three
# commands must agree on the verdict, and the verdict and counts must match
# the table. The certificate from --ranks 0 supplies the obligation count.
# Audit cases account for the preceding library obligations separately.
# With --record, read the input column and print the observed counts and
# verdicts.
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
[ -x build/compiler/checker ] || fail 'no compiled checker at build/compiler/checker'
[ -f checker/reference.sh ] || fail 'no checker/reference.sh'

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
. compiler/frame.sh
BOYMOO_GROUND=spec/ground.txt
export BOYMOO_GROUND
# The measures of the startup library, as aids (measure F M REL "default").
measures=build/termination/library.measures
if grep -q "^library form " "$expected"
then
  [ -f "$measures" ] ||
    fail "no $measures: run sh review/termination/run.sh first"
fi

case_inputs() {
  startup_target=
  case $1 in
    spec/example)
      library=$scratch/empty
      statements=spec/example/statements.txt
      aids=$scratch/empty ;;
    'library form '*)
      target=${1#library form }
      library=$scratch/prefix
      statements=$scratch/statement
      startup_target=$scratch/audit-library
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
    raise SystemExit("No startup event declares {}.".format(target.decode("ascii")))

prefix.write_bytes(reader.canonical(forms[:i - 1]))
statement.write_bytes(reader.canonical([form]))
PY
        fail "could not prepare startup proof case $target"
      cat "$library" "$statements" > "$startup_target" ;;
    *)
      library=$exported/library.statements
      statements=$exported/books/$1.statements
      aids=$exported/books/$1.aids ;;
  esac
}

check_inputs() {
  result=$1
  shift
  if [ "$1" = --startup-audit ]
  then
    audit=1
    shift
  else
    audit=
  fi
  {
    if [ -n "$audit" ]; then frame_startup_audit; fi
    frame_field spec/ground.txt
    for field do frame_field "$field"; done
  } > "$scratch/check.frame"
  build/compiler/checker < "$scratch/check.frame" > "$scratch/core" \
    && sh checker/reference.sh "$scratch/check.frame" > "$scratch/reference" \
    && sh checker-js/check.sh ${audit:+--startup-audit} "$@" node > "$scratch/javascript" \
    || fail "checker command failed on $input"
  for path in core reference javascript
  do
    if ! IFS= read -r line < "$scratch/$path" || [ -z "$line" ]; then
      fail "the $path checker did not write a complete verdict on $input"
    fi
    printf '%s\n' "$line" > "$scratch/$path.line"
  done
  if ! cmp -s "$scratch/core.line" "$scratch/reference.line" ||
     ! cmp -s "$scratch/core.line" "$scratch/javascript.line"
  then
    cat "$scratch/core" "$scratch/reference" "$scratch/javascript" >&2
    fail "checkers disagreed on $input"
  fi
  cp "$scratch/core.line" "$result"
}

check_case() {
  certificate=$1
  verdict_file=$2
  if [ -n "$startup_target" ]
  then
    cat "$scratch/prefix.skips" "$certificate" > "$scratch/audit.proofs"
    check_inputs "$verdict_file" --startup-audit "$startup_target" "$scratch/empty" \
      "$scratch/empty" "$scratch/audit.proofs"
  elif [ -s "$library" ]
  then
    check_inputs "$verdict_file" --startup-audit "$library" "$statements" "$certificate" "$scratch/empty"
  else
    check_inputs "$verdict_file" "$library" "$statements" "$certificate" "$scratch/empty"
  fi
}

# Count how many of the target's obligations were skipped or given.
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
      if (files != 2)
        exit 1
      before = unproved(prefix)
      obligations = unproved(line[1]) - before
      left = unproved(line[2]) - before
      if (before < 0 || obligations < 0 || left < 0 || left > obligations)
        exit 1
      printf "%d\t%d\t%s\n", obligations - left, obligations, line[2]
    }' "$scratch/count" "$scratch/verdict"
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
    prefix_verdict=accepted
    if [ -n "$startup_target" ]
    then
      sh prover/driver/prove.sh --ranks 0 "$scratch/empty" "$library" > "$scratch/prefix.skips" ||
        fail "could not list the preceding obligations of $input"
      check_inputs "$scratch/prefix.verdict" --startup-audit "$library" "$scratch/empty" \
        "$scratch/empty" "$scratch/prefix.skips"
      prefix_verdict=$(cat "$scratch/prefix.verdict")
    elif [ -s "$library" ]
    then
      if [ ! -s "$scratch/startup.verdict" ]
      then
        check_inputs "$scratch/startup.verdict" --startup-audit "$library" "$scratch/empty" \
          "$scratch/empty" "$scratch/empty"
      fi
      prefix_verdict=$(cat "$scratch/startup.verdict")
    fi
    if [ "$input" = spec/example ]
    then
      sh prover/driver/prove.sh --checked --sets "$sets" "$library" "$statements" "$aids" > "$scratch/proofs" ||
        fail "could not prove and check $input"
    else
      sh prover/driver/prove.sh --sets "$sets" "$library" "$statements" "$aids" > "$scratch/proofs" ||
        fail "could not prove $input"
    fi
    sh prover/driver/prove.sh --sets "$sets" --ranks 0 "$library" "$statements" "$aids" > "$scratch/skips" ||
      fail "could not write the skip entries of $input"
    check_case "$scratch/skips" "$scratch/count"
    check_case "$scratch/proofs" "$scratch/verdict"
    if ! observed=$(observed_result)
    then
      cat "$scratch/count" "$scratch/verdict" >&2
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
