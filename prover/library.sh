#!/bin/sh
# Prove the initial-world library's obligations and write its certificate
# (spec/formats.md, section 6). From the root of the repository, after sh prover/build-all.sh,
# sh compiler/build-prover.sh and sh review/termination/run.sh:
#
#     sh prover/library.sh [-j JOBS] [-p PIECE] [-t SECONDS] [-s SETS] [-a | -f] OUT
#     sh prover/library.sh --check PROOFS
#
# The obligations of build/export/library.statements, the statements that
# sh forms/forms.sh obligations names (spec/formats.md, section 6), are
# proved in three passes. First in pieces: PIECE (20) consecutive
# obligations, with the statements between them, given to the driver as the
# statements, and the statements before the piece as the library. Then
# alone: each obligation that its piece left as a skip, or whose piece did
# not end within the time, given to the driver as the one statement, with
# the statements before it as the library. Last, each obligation still
# unproved is given to each set alone, in the order of SETS, until one
# proves it: a set alone holds less memory than the driver trying the sets
# in turn. By default SETS is L1,H2,T1,H4,H3,B2,T3,B1,T2,T4,H1, the
# driver's order with L1 and H2 first, the order with which the library has
# been proved in full (PLAN.md, step 6): L1 alone proves the theorems about
# the warrants of loop$ functions, such as APPLY$-UNTIL$, for which the
# driver runs out of memory. The driver is the compiled driver,
# build/compiler/prover, run by prover/driver/prove.sh. Each run of it has
# SECONDS (600) and the heap limit built into the executable
# (compiler/build-prover.sh); JOBS (3) run at a time. The aids are the
# measures that sh review/termination/run.sh writes, each a form
# (measure F M REL "default").
#
# Every text is read as forms, never as lines, with sh forms/forms.sh. The
# proofs are joined in the order of the library. A piece is proved with the
# statements before it as given, so it may state again a helper entry that
# an earlier piece stated, under the same name: sh forms/forms.sh repeats
# leaves out a define, lemma or choose entry whose head was written before,
# with its proofs and, for a definition, the measure or skip entry that
# follows it for it. An obligation that no run proved keeps its skip entry,
# and a checker then counts it as given. OUT ends up holding the library's
# proofs, and the script prints how many obligations are proved.
#
# The cache is build/prover/library-compiled/. A run reuses completed
# attempts from its cache. With -a it only joins them. With -f it empties
# its cache first, as it must after the prover changes.
# --check verifies the certificate with both checkers in startup audit mode.

set -u
export LC_ALL=C

jobs=3
piece=20
seconds=600
sets=L1,H2,T1,H4,H3,B2,T3,B1,T2,T4,H1
assemble_only=0
fresh=0
usage() {
  printf '%s\n' 'usage: sh prover/library.sh [-j JOBS] [-p PIECE] [-t SECONDS] [-s SETS] [-a | -f] OUT' \
    '       sh prover/library.sh --check PROOFS' >&2
  exit 2
}
fail() {
  echo "prover/library.sh: $*" >&2
  exit 1
}

library=build/export/library.statements
work=build/prover/library-compiled
measures=build/termination/library.measures

if [ "${1-}" = --check ]; then
  [ "$#" -eq 2 ] || usage
  [ -f "$2" ] || fail "no certificate $2"
  python3 -B -c 'import sys
sys.path.insert(0, "checks")
from admission import initial_world_agrees
sys.exit(not initial_world_agrees())' || fail 'Run sh export/book.sh :library to verify the startup library.'
  scratch=${BOYMOO_SCRATCH:-$work}/check.$$
  mkdir -p "$scratch" || exit 2
  trap 'rm -rf "$scratch"' 0
  trap 'exit 1' HUP INT TERM
  : > "$scratch/empty"
  set -- --startup-audit "$library" "$scratch/empty" "$scratch/empty" "$2"
  BOYMOO_GROUND=spec/ground.txt sh compiler/check.sh "$@" > "$scratch/core" || fail 'The compiled checker stopped.'
  BOYMOO_GROUND=spec/ground.txt sh checker-js/check.sh "$@" node > "$scratch/javascript" ||
    fail 'The JavaScript checker stopped.'
  core=$(sed -n 1p "$scratch/core")
  javascript=$(sed -n 1p "$scratch/javascript")
  [ -n "$core" ] && [ "$core" = "$javascript" ] || fail 'The checkers gave different verdicts.'
  printf '%s\n' "$core"
  case $core in accepted|provisional\ *) exit 0 ;; *) exit 1 ;; esac
fi

# The forms tool on texts whose symbols are of the packages of the library.
forms() {
  sh forms/forms.sh -p "$library" "$@"
}

# The number of the statement of obligation $1 (counted from 1): line $1 of
# the list of numbers that forms/forms.sh obligations wrote.
statement_of() {
  awk -v k="$1" 'NR == k { print; exit }' "$work/obligations"
}

# The skip entry of obligation $1, written to the file $2.
skip_of() {
  forms range "$1" "$1" "$work/skips" > "$2"
}

# Whether the proofs $1 exist and do not hold the skip entry in the file $2.
proves() {
  [ -s "$1" ] && found=$(forms find "$2" "$1") && [ -z "$found" ]
}

# One run of the driver (the script calls itself for each). FIRST and LAST
# are the numbers of the first and the last statement given.
if [ "${1-}" = --run ]
then
  [ "$#" -eq 5 ] || exit 0
  seconds=$2
  kind=$3
  first=$4
  last=$5
  unit=$work/$kind/$first
  rm -rf "$unit"
  mkdir -p "$unit" || exit 2
  sh forms/forms.sh range 1 "$((first - 1))" "$library" > "$unit/library" || exit 2
  sh forms/forms.sh range "$first" "$last" "$library" > "$unit/statements" || exit 2
  start=$(date +%s)
  timeout -k 5 "$seconds" sh prover/driver/prove.sh "$unit/library" "$unit/statements" \
    "$work/aids" > "$unit/proofs" 2> "$unit/errors"
  status=$?
  rm -f "$unit/library" "$unit/statements"
  [ "$status" -eq 0 ] || rm -f "$unit/proofs"
  printf '%s %s %d %d\n' "$first" "$last" "$status" "$(($(date +%s) - start))" > "$unit/status.tmp"
  mv "$unit/status.tmp" "$unit/status"
  exit 0
fi

# Obligation K given to each set alone, until one proves it.
if [ "${1-}" = --alone ]
then
  [ "$#" -eq 4 ] || exit 0
  seconds=$2
  sets=$3
  k=$4
  unit=$work/alone/$k
  rm -rf "$unit"
  mkdir -p "$unit" || exit 2
  n=$(statement_of "$k")
  skip_of "$k" "$unit/skip" || exit 2
  sh forms/forms.sh range 1 "$((n - 1))" "$library" > "$unit/library" || exit 2
  sh forms/forms.sh range "$n" "$n" "$library" > "$unit/statements" || exit 2
  for set in $(echo "$sets" | tr , ' ')
  do
    start=$(date +%s)
    timeout -k 5 "$seconds" sh prover/driver/prove.sh --sets "$set" "$unit/library" \
      "$unit/statements" "$work/aids" > "$unit/proofs.$set" 2> "$unit/errors.$set"
    status=$?
    printf '%s %d %d\n' "$set" "$status" "$(($(date +%s) - start))" >> "$unit/tried"
    if [ "$status" -eq 0 ] && proves "$unit/proofs.$set" "$unit/skip"
    then
      mv "$unit/proofs.$set" "$unit/proofs"
      break
    fi
    rm -f "$unit/proofs.$set"
  done
  rm -f "$unit/library" "$unit/statements"
  echo done > "$unit/status.tmp"
  mv "$unit/status.tmp" "$unit/status"
  exit 0
fi

while [ "$#" -gt 0 ]
do
  case $1 in
    -j)
      [ "$#" -ge 2 ] || usage
      jobs=$2
      shift 2 ;;
    -p)
      [ "$#" -ge 2 ] || usage
      piece=$2
      shift 2 ;;
    -t)
      [ "$#" -ge 2 ] || usage
      seconds=$2
      shift 2 ;;
    -s)
      [ "$#" -ge 2 ] || usage
      sets=$2
      shift 2 ;;
    -a)
      assemble_only=1
      shift ;;
    -f)
      fresh=1
      shift ;;
    -*)
      usage ;;
    *)
      break ;;
  esac
done
[ "$#" -eq 1 ] || usage
[ "$assemble_only" -eq 1 ] && [ "$fresh" -eq 1 ] && usage
out=$1
[ -s "$library" ] || fail "no $library: run sh export/run.sh first"
[ -f "$measures" ] || fail "no $measures: run sh review/termination/run.sh first"
[ "$assemble_only" -eq 1 ] || [ -x build/compiler/prover ] ||
  fail 'no build/compiler/prover: run sh compiler/build-prover.sh first'
[ "$fresh" -eq 0 ] || rm -rf "$work" || exit 2
mkdir -p "$work/piece" "$work/single" "$work/alone" "$work/join" || exit 2

cp "$measures" "$work/aids" || exit 2

# The obligations: the number of each statement that has one, and its skip
# entry, the K-th skip entry for the K-th number.
sh forms/forms.sh obligations "$library" > "$work/obligations" || exit 2
sh forms/forms.sh skips "$library" > "$work/skips" || exit 2
total=$(awk 'END { print NR }' "$work/obligations")

# The pieces: for each run of PIECE obligations, the numbers of its first
# and last obligations and of their statements.
awk -v n="$piece" '
    (NR - 1) % n == 0 { if (NR > 1) print a, b, first, last; a = NR; first = $1 }
    { b = NR; last = $1 }
    END { if (NR) print a, b, first, last }' "$work/obligations" > "$work/pieces"

# The obligations of the piece that begins with obligation $1 and ends with
# obligation $2 that its proofs $3 do not prove, one number a line: every
# one if the piece did not end, and otherwise each whose skip entry its
# proofs hold.
left_by_piece() {
  if [ -s "$3" ]
  then
    forms range "$1" "$2" "$work/skips" > "$work/join/skips.$1" || exit 2
    forms find "$3" "$work/join/skips.$1" | awk -v a="$1" '{ print a + $1 - 1 }'
  else
    awk -v a="$1" -v b="$2" 'BEGIN { for (k = a; k <= b; k++) print k }'
  fi
}

if [ "$assemble_only" -eq 0 ]
then
  # First pass: every piece not already run.
  while read -r a b first last
  do
    [ -f "$work/piece/$first/status" ] || echo "piece $first $last"
  done < "$work/pieces" \
    | xargs -P "$jobs" -n 3 sh prover/library.sh --run "$seconds" || exit 2

  # Second pass: each obligation of a piece that did not end, or that its
  # piece left as a skip, not already run alone.
  while read -r a b first last
  do
    left_by_piece "$a" "$b" "$work/piece/$first/proofs"
  done < "$work/pieces" > "$work/left" || exit 2
  while read -r k
  do
    n=$(statement_of "$k")
    [ -f "$work/single/$n/status" ] || echo "single $n $n"
  done < "$work/left" \
    | xargs -P "$jobs" -n 3 sh prover/library.sh --run "$seconds" || exit 2

  # Third pass: each obligation that neither its piece nor its own run
  # proved, not already given to the sets alone.
  while read -r k
  do
    n=$(statement_of "$k")
    skip_of "$k" "$work/join/skip" || exit 2
    if ! proves "$work/single/$n/proofs" "$work/join/skip" && [ ! -f "$work/alone/$k/status" ]
    then
      echo "$k"
    fi
  done < "$work/left" \
    | xargs -P "$jobs" -n 1 sh prover/library.sh --alone "$seconds" "$sets" || exit 2
fi

# The proof of obligation $1 alone, if there is one: from the sets alone,
# else from its own run of the driver; otherwise its skip entry.
best_of() {
  n=$(statement_of "$1")
  skip_of "$1" "$work/join/skip" || exit 2
  if proves "$work/alone/$1/proofs" "$work/join/skip"
  then
    cat "$work/alone/$1/proofs"
  elif proves "$work/single/$n/proofs" "$work/join/skip"
  then
    cat "$work/single/$n/proofs"
  else
    cat "$work/join/skip"
  fi
}

# Join: each piece's proofs with each skip entry of its obligations replaced
# by the proof of that obligation alone where there is one; for a piece
# that did not end, the proofs of its obligations alone, or their skip
# entries. The skip entries of a piece's proofs stand in the order of its
# obligations, so the K-th of them is that of the K-th obligation it left.
: > "$out.joined" || exit 2
while read -r a b first last
do
  proofs=$work/piece/$first/proofs
  if [ -s "$proofs" ]
  then
    left_by_piece "$a" "$b" "$proofs" > "$work/join/left" || exit 2
    forms range "$a" "$b" "$work/skips" > "$work/join/skips.$a" || exit 2
    forms find "$work/join/skips.$a" "$proofs" > "$work/join/places" || exit 2
    count=$(forms count "$proofs") || exit 2
    from=1
    exec 3< "$work/join/left"
    while read -r place
    do
      read -r k <&3
      forms range "$from" "$((place - 1))" "$proofs" >> "$out.joined" || exit 2
      best_of "$k" >> "$out.joined"
      from=$((place + 1))
    done < "$work/join/places"
    exec 3<&-
    forms range "$from" "$count" "$proofs" >> "$out.joined" || exit 2
  else
    k=$a
    while [ "$k" -le "$b" ]
    do
      best_of "$k" >> "$out.joined"
      k=$((k + 1))
    done
  fi
done < "$work/pieces"
forms repeats "$out.joined" > "$out.tmp" || exit 2
rm -f "$out.joined"
mv "$out.tmp" "$out"

skips=$(forms find "$work/skips" "$out" | awk 'END { print NR }')
echo "$((total - skips)) of $total obligations of the library proved; $skips left as skips; $(wc -c < "$out" | tr -d ' ') bytes in $out"
