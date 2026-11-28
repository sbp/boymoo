#!/bin/sh
# Whether the two readers of the text of spec/formats.md give the same
# canonical text: the canonicaliser, which canonicaliser/canonicalise.sh
# runs on the reference runner, and checks/reader.py, written apart from it
# in Python for tests.  From the root of the repository:
#
#   sh checks/texts.sh
#
# Each text is given to both with the same arguments, and the two must write
# the same canonical text, or reject it at the same form of the same file.
# The texts are every file of the repository in the format: spec/ground.txt,
# spec/example/, checks/expected/, compiler/bench/*.program,
# compiler/test-symbols.txt, the sources of the canonicaliser and the forms
# tool and their test texts, and the inputs of every case of checker/cases
# and checker-js/cases, where a case's library, library's proofs,
# statements and proofs are given together, in that order.  It prints a
# line for each text on which the two differ, and a last line with the
# counts; it exits with status 0 only if they agree on every text.  It needs
# python3, and RUNNER as canonicaliser/canonicalise.sh does.  It writes
# into build/texts/.

if [ -z "$RUNNER" ]
then
  RUNNER=build/runner/boymoo-run
  make -s -f runner/Makefile > /dev/null || exit 2
fi
export RUNNER

t=build/texts
mkdir -p "$t" || exit 2
n=0
accepted=0
rejected=0
bad=0

# The file and form that a reader's message on standard error, in the file
# $1, names.
place() {
  sed -n 's/^[^:]*: \(.*: form [0-9]*\): .*/\1/p' "$1"
}

# Gives the arguments to both readers and compares what they write.
both() {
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
  canonicaliser/package.core
do
  both "$f"
done
both -p spec/example/statements.txt spec/example/proofs.txt
both -p canonicaliser/package.core canonicaliser/canonicaliser.core
both -p canonicaliser/package.core forms/forms.core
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
