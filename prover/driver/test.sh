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
# between. An input is spec/example, "library form N" (the statement in form N
# of the library's statements, with the forms before it as the library) or an
# exported book.
# For each input the compiled driver (prover/driver/prove.sh), with the sets
# named by --sets (all eleven if none are), writes a proof file; the checker in
# ACL2 Core, compiled (compiler/check.sh), and the JavaScript checker
# (checker-js/check.sh) judge it; and the two must give the same verdict, which
# with the two counts must be the table's. The number of obligations is the
# number of skip entries that the compiled checker counts in the proof file
# that the driver writes with no rank tried (--ranks 0): one entry for each
# statement that has obligations. With --record nothing is compared with the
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
: > "$scratch/library.aids"
# The aids of an input "library form N" are the measures that ACL2 stores for
# the library, as aids (measure F M REL "default"), which
# sh review/termination/run.sh writes.
measures=build/termination/library.measures
if grep -q "^library form " "$expected"
then
  [ -f "$measures" ] ||
    fail "no $measures: run sh review/termination/run.sh first"
  cp "$measures" "$scratch/library.aids"
fi

case_inputs() {
  case $1 in
    spec/example)
      library=$scratch/empty
      statements=spec/example/statements.txt
      aids=$scratch/empty ;;
    'library form '*)
      number=${1#library form }
      library=$scratch/prefix
      statements=$scratch/statement
      aids=$scratch/library.aids
      # Form N of the library's statements, and the forms before it,
      # each in canonical text, read as whole forms by checks/reader.py.
      python3 -B - "$number" "$exported/library.statements" "$library" "$statements" <<'PY' ||
import sys
sys.path.insert(0, "checks")
import reader
number, source, prefix, statement = int(sys.argv[1]), *sys.argv[2:]
with open("spec/ground.txt", "rb") as ground, open(source, "rb") as text:
    forms = reader.forms(text.read(), reader.packages_of(ground.read()))
if not 1 <= number <= len(forms):
    sys.exit(1)
with open(prefix, "wb") as out:
    out.write(reader.canonical(forms[:number - 1]))
with open(statement, "wb") as out:
    out.write(reader.canonical(forms[number - 1:number]))
PY
        fail "library has no statement $number" ;;
    *)
      library=$exported/library.statements
      statements=$exported/books/$1.statements
      aids=$exported/books/$1.aids ;;
  esac
}

# The proved count, the obligation count and the verdict, with tabs between,
# from the verdict lines of the compiled checker on the proof file with no
# rank tried ($scratch/count) and on the proof file ($scratch/core), and of
# the JavaScript checker on the proof file ($scratch/second). The skipped
# count of the first is the number of obligations, and that of the second
# the number left unproved; the second and the third must be the same line.
observed_result() {
  awk '
    function skipped(verdict, words) {
      if (verdict == "accepted")
        return 0
      if (verdict ~ /^provisional skipped [0-9]+ assumed [0-9]+ given-definitions [0-9]+ given-facts [0-9]+$/) {
        split(verdict, words, " ")
        return words[3] + 0
      }
      return -1
    }
    FNR == 1 {
      line[++files] = $0
    }
    END {
      if (files != 3 || line[2] != line[3])
        exit 1
      obligations = skipped(line[1])
      left = skipped(line[2])
      if (obligations < 0 || left < 0 || left > obligations)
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
    sh prover/driver/prove.sh --sets "$sets" "$library" "$statements" "$aids" > "$scratch/proofs" ||
      fail "could not prove $input"
    sh prover/driver/prove.sh --sets "$sets" --ranks 0 "$library" "$statements" "$aids" > "$scratch/skips" ||
      fail "could not write the skip entries of $input"
    sh compiler/check.sh "$library" "$statements" "$scratch/skips" > "$scratch/count" ||
      fail "compiled checker failed on the skip entries of $input"
    sh compiler/check.sh "$library" "$statements" "$scratch/proofs" > "$scratch/core" ||
      fail "compiled checker failed on $input"
    NODE_OPTIONS="${NODE_OPTIONS:+$NODE_OPTIONS }--max-old-space-size=704" \
      sh checker-js/check.sh "$library" "$statements" "$scratch/proofs" node > "$scratch/second" ||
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
