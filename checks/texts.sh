# Whether the two readers of the text of spec/formats.md give the same
# canonical text: the canonicaliser, which canonicaliser/canonicalise.sh
# runs, and checks/reader.py, written apart from it in Python for tests.
# From the root of the repository:
#
#   sh checks/texts.sh
#   sh checks/texts.sh K N
#
# Each text is given to both with the same arguments, and the two must write
# the same canonical text, or reject it at the same form of the same file.
# The texts are every file of the repository in the format: spec/ground.txt,
# spec/example/, checks/expected/, compiler/bench/*.program,
# compiler/test-symbols.txt, the sources of the canonicaliser, forms tool
# and checker, the canonicaliser and forms test texts,
# bootstrap/light-to-core.core, and the inputs of each checker case. A
# case's library, library proofs, statements and proofs are given together,
# in that order. It prints a
# line for each text on which the two differ, and a last line with the
# counts; it exits with status 0 only if they agree on every text.  Given
# K and N, with 0 < K <= N, it compares only the texts numbered I, counting
# from 1 in the order above, for which I - K is a multiple of N, so that N
# runs with K from 1 to N compare each text once.  It needs python3, and
# RUNNER as canonicaliser/canonicalise.sh does, which it builds unless
# BOYMOO_SUITE is set.  It writes into build/texts/, or into texts/ under
# the directory BOYMOO_SCRATCH if that is set.

if [ $# -eq 2 ] && [ "$1" -gt 0 ] && [ "$1" -le "$2" ]
then
  k=$1
  shares=$2
elif [ $# -eq 0 ]
then
  k=1
  shares=1
else
  echo "usage: sh checks/texts.sh [K N]" >&2
  exit 2
fi

if [ -z "$RUNNER" ]
then
  RUNNER=build/runner/boymoo-run
  if [ -z "$BOYMOO_SUITE" ]
  then
    make -s -j 1 -f runner/Makefile || exit 2
  fi
fi
export RUNNER

if [ -n "$BOYMOO_SCRATCH" ]
then
  t=${BOYMOO_SCRATCH%/}/texts
else
  t=build/texts
fi
mkdir -p "$t" || exit 2
i=0
n=0
accepted=0
rejected=0
bad=0

# The file and form that a reader's message on standard error, in the file
# $1, names.
place() {
  sed -n 's/^[^:]*: \(.*: form [0-9]*\): .*/\1/p' "$1"
}

# Gives the arguments to both readers and compares what they write, if
# the text is one of those that this run compares.
both() {
  i=$((i + 1))
  if [ $(((i - k) % shares)) -ne 0 ]
  then
    return
  fi
  n=$((n + 1))
  sh canonicaliser/canonicalise.sh "$@" > "$t/one" 2> "$t/one.err"
  one=$?
  python3 checks/reader.py "$@" > "$t/two" 2> "$t/two.err"
  two=$?
  if [ $one -eq 0 ] && [ $two -eq 0 ]
  then
    if cmp -s "$t/one" "$t/two"
    then
      accepted=$((accepted + 1))
    else
      echo "  $*: the two canonical texts differ"
      bad=$((bad + 1))
    fi
  elif [ $one -eq 1 ] && [ $two -eq 1 ]
  then
    if [ -n "$(place "$t/one.err")" ] && [ "$(place "$t/one.err")" = "$(place "$t/two.err")" ]
    then
      rejected=$((rejected + 1))
    else
      echo "  $*: rejected at different places: $(cat "$t/one.err") / $(cat "$t/two.err")"
      bad=$((bad + 1))
    fi
  else
    echo "  $*: the canonicaliser exits with status $one, checks/reader.py with $two: $(cat "$t/one.err" "$t/two.err")"
    bad=$((bad + 1))
  fi
}

for f in spec/ground.txt spec/example/statements.txt checks/expected/facts.txt \
  checks/expected/edge.txt compiler/bench/*.program compiler/test-symbols.txt \
  canonicaliser/package.core bootstrap/light-to-core.core
do
  both "$f"
done
both -p spec/example/statements.txt spec/example/proofs.txt
both -p canonicaliser/package.core canonicaliser/canonicaliser.core
both -p canonicaliser/package.core forms/forms.core
sources=$(sh checker/build.sh --sources) || exit 2
set -- $sources
checker_package=$1
shift
both "$checker_package"
for f do
  both -p "$checker_package" "$f"
done
for f in forms/test/*.txt
do
  both "$f"
done

for f in canonicaliser/test/accept/*.txt canonicaliser/test/reject/*.txt
do
  if [ -f "${f%.txt}.p" ]
  then
    both -p "${f%.txt}.p" "$f"
  else
    both "$f"
  fi
done

for d in checker/cases/*/ checker-js/cases/*/
do
  set --
  for input in library library-proofs statements proofs
  do
    if [ -f "$d$input.txt" ]
    then
      set -- "$@" "$d$input.txt"
    fi
  done
  if [ $# -gt 0 ]
  then
    both "$@"
  fi
done

if [ $bad -eq 0 ]
then
  echo "the two readers agree on all $n texts: $accepted canonicalised, $rejected rejected at the same form"
else
  echo "the two readers differ on $bad of $n texts"
  exit 1
fi
