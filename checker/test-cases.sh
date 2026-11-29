#!/bin/sh
# The checkers on the cases, from the root of the repository:
#
#   sh checker/test-cases.sh DIRECTORY...
#   sh checker/test-cases.sh -a DIRECTORY...
#
# Each DIRECTORY is spec/example or a case directory of checker/cases/ or
# checker-js/cases/.  A case directory holds the four inputs of
# spec/formats.md, section 5, as library.txt, statements.txt, proofs.txt
# and library-proofs.txt, a missing file being an empty input, and
# verdict.txt, which holds one line: the first line that a checker must
# write.  spec/example must give accepted.  On each DIRECTORY, three
# checkers must give that line: the checker of checker/ on the reference
# runner (checker/quote.sh), the compiled checker, build/compiler/checker,
# as the whole of its output (compiler/check.sh), and the JavaScript
# checker under node, as the first line of its output (checker-js/check.sh).
# With -a, ACL2 computes the checker's verdicts instead, with the same
# functions, in one process (checker/acl2-check.sh), and each must be that
# line.
#
# It prints a line for each DIRECTORY that fails and a last line that says
# whether all passed, and exits with status 1 if any failed.  It writes what
# each checker gave to BOYMOO_SCRATCH, or to build/checker/test-cases/.
# It first builds what it uses: the runner, or uses the one that RUNNER
# names; the checker, with checker/build.sh; and the compiled checker, with
# compiler/build-checker.sh.  Under the commit suite (suite/README.md),
# which sets BOYMOO_SUITE, the suite has built them.  It needs node, and
# with -a, acl2.

export LC_ALL=C

acl2=0
if [ "${1-}" = -a ]
then
  acl2=1
  shift
fi
if [ $# -eq 0 ]
then
  echo 'usage: sh checker/test-cases.sh [-a] DIRECTORY...' >&2
  exit 2
fi

work=${BOYMOO_SCRATCH:-build/checker/test-cases}
work=${work%/}
mkdir -p "$work/q" || exit 2
: > "$work/empty"

if [ -z "${BOYMOO_SUITE-}" ]
then
  if [ $acl2 -eq 1 ]
  then
    sh checker/build.sh || exit 2
  else
    if [ -z "${RUNNER-}" ]
    then
      make -s -f runner/Makefile > /dev/null || exit 2
    fi
    if ! sh compiler/build-checker.sh > "$work/build-checker.log" 2>&1
    then
      cat "$work/build-checker.log" >&2
      exit 2
    fi
  fi
fi
RUNNER=${RUNNER:-build/runner/boymoo-run}

newline='
'

# Sets verdict to the verdict that the directory $1 must give, the first
# line of its verdict.txt, which must hold no other line; or to the reason
# that there is none, and then fails.
expected() {
  if [ "$1" = spec/example ]
  then
    verdict=accepted
    return 0
  fi
  if [ ! -f "$1/verdict.txt" ]
  then
    verdict="no verdict.txt"
    return 1
  fi
  verdict=$(cat "$1/verdict.txt")
  if [ "${verdict%%"$newline"*}" != "$verdict" ]
  then
    verdict="verdict.txt holds more than one line"
    return 1
  fi
}

# Sets library, statements, proofs and library_proofs to the files of the
# four inputs of the directory $1, the empty file for each that is missing.
inputs() {
  library=$1/library.txt
  statements=$1/statements.txt
  proofs=$1/proofs.txt
  library_proofs=$1/library-proofs.txt
  [ -f "$library" ] || library=$work/empty
  [ -f "$statements" ] || statements=$work/empty
  [ -f "$proofs" ] || proofs=$work/empty
  [ -f "$library_proofs" ] || library_proofs=$work/empty
}

n=0
bad=0
tab=$(printf '\t')

if [ $acl2 -eq 1 ]
then
  : > "$work/list"
  : > "$work/expected"
  for d
  do
    d=${d%/}
    n=$((n + 1))
    if ! expected "$d"
    then
      echo "  $d: $verdict"
      bad=$((bad + 1))
      continue
    fi
    inputs "$d"
    printf '%s %s %s %s %s\n' "$d" "$library" "$statements" "$proofs" "$library_proofs" \
      >> "$work/list"
    printf '%s\t%s\n' "$d" "$verdict" >> "$work/expected"
  done
  sh checker/acl2-check.sh < "$work/list" > "$work/acl2"
  if ! cmp -s "$work/expected" "$work/acl2"
  then
    awk -F "$tab" '
      NR == FNR {
        given[$1] = $2
        seen[$1] = 1
        next
      }
      !($1 in seen) || given[$1] != $2 {
        print "  " $1 ": expected \"" $2 "\", ACL2 gives \"" given[$1] "\""
      }' "$work/acl2" "$work/expected" > "$work/acl2-failures"
    cat "$work/acl2-failures"
    failures=$(wc -l < "$work/acl2-failures" | tr -d ' ')
    if [ "$failures" -eq 0 ]
    then
      echo "  ACL2 does not give one line for each input; see $work/acl2"
      failures=1
    fi
    bad=$((bad + failures))
  fi
  if [ $bad -eq 0 ]
  then
    echo "ACL2 gives the verdict of all $n inputs"
  else
    echo "ACL2: FAILED on $bad of $n inputs"
    exit 1
  fi
  exit 0
fi

. checker/quote.sh
. compiler/frame.sh
quote spec/ground.txt > "$work/q/ground"
frame_field spec/ground.txt > "$work/ground.frame"
printf 'input\texpected\treference runner\tcompiled\tchecker-js\n' > "$work/verdicts"

for d
do
  d=${d%/}
  n=$((n + 1))
  if ! expected "$d"
  then
    echo "  $d: $verdict"
    bad=$((bad + 1))
    continue
  fi
  inputs "$d"

  quote "$library" > "$work/q/library"
  quote "$statements" > "$work/q/statements"
  quote "$proofs" > "$work/q/proofs"
  quote "$library_proofs" > "$work/q/library-proofs"
  one=$(run_check "$work/q/ground" "$work/q/library" "$work/q/statements" "$work/q/proofs" \
    "$work/q/library-proofs" | sed -n 1p)

  {
    cat "$work/ground.frame"
    frame_field "$library"
    frame_field "$statements"
    frame_field "$proofs"
    frame_field "$library_proofs"
  } | build/compiler/checker > "$work/compiled" 2> "$work/compiled.err"
  compiled_status=$?
  two=$(sed -n 1p "$work/compiled")
  printf '%s\n' "$verdict" > "$work/expected"

  three=
  if sh checker-js/check.sh "$library" "$statements" "$proofs" "$library_proofs" node \
    > "$work/js" 2> "$work/js.err"
  then
    three=$(sed -n 1p "$work/js")
  fi

  printf '%s\t%s\t%s\t%s\t%s\n' "$d" "$verdict" "$one" "$two" "$three" >> "$work/verdicts"
  if [ "$one" != "$verdict" ] || [ "$three" != "$verdict" ] || [ $compiled_status -ne 0 ] ||
     ! cmp -s "$work/compiled" "$work/expected"
  then
    echo "  $d: expected \"$verdict\"; the reference runner gives \"$one\", the compiled checker \"$two\" (status $compiled_status), checker-js \"$three\""
    bad=$((bad + 1))
  fi
done

if [ $bad -eq 0 ]
then
  echo "the reference runner, the compiled checker and checker-js each give the verdict of all $n inputs"
else
  echo "FAILED on $bad of $n inputs"
  exit 1
fi
