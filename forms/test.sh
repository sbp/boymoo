#!/bin/sh
# The tests of the forms tool.  From the root of the repository:
#
#   sh forms/test.sh
#
# It runs forms/forms.sh, which runs the compiled forms tool, and checks
# that:
#
#   1. each line NAME ARGUMENTS of forms/test/cases.txt, run as
#      sh forms/forms.sh ARGUMENTS, writes forms/test/expected/NAME;
#   2. a text that breaks a rule of the format is rejected at the form that
#      fails (forms/test/bad.txt, form 3);
#   3. the forms numbered from 1 to the count of each file of the repository
#      that the canonicaliser's tests canonicalise are, by range, the
#      canonical text that canonicaliser/canonicalise.sh writes;
#   4. the compiled forms tool and the forms tool on the reference runner
#      (TOOLS_ON_RUNNER) write the same bytes, the same errors and the same
#      status on each case of 1 and 2, and on spec/ground.txt by range.
#
# The reference runner is RUNNER, or build/runner/boymoo-run, which it
# builds with runner/Makefile; under BOYMOO_SUITE, which the suite of
# suite/README.md sets and whose job runner.build builds the runner, it
# does not build it, and fails if it is missing.
#
# It prints a line for each failure and for each group, and a last line that
# says whether all passed.  It writes into build/forms/test/, or into
# BOYMOO_SCRATCH/test/ if BOYMOO_SCRATCH is set.

t=${BOYMOO_SCRATCH:-build/forms}
t=${t%/}/test
mkdir -p "$t" || exit 2

if [ -z "$RUNNER" ]
then
  RUNNER=build/runner/boymoo-run
  if [ -z "$BOYMOO_SUITE" ]
  then
    if ! make -s -f runner/Makefile > "$t/runner-build.log" 2>&1
    then
      cat "$t/runner-build.log" >&2
      exit 2
    fi
  elif [ ! -x "$RUNNER" ]
  then
    echo "forms/test.sh: $RUNNER is missing; under BOYMOO_SUITE the job runner.build builds it" >&2
    exit 2
  fi
fi
export RUNNER

failed=0

# Prints the group's line and records a failure.
group() {
  if [ "$2" -eq 0 ]
  then
    echo "ok $1"
  else
    echo "FAIL $1: $2 failed"
    failed=1
  fi
}

# 1. The cases and what each writes.
n=0
bad=0
while read -r name arguments
do
  n=$((n + 1))
  if ! sh forms/forms.sh $arguments > "$t/out" 2> "$t/err"
  then
    echo "  $name: failed: $(cat "$t/err")"
    bad=$((bad + 1))
  elif ! cmp -s "$t/out" "forms/test/expected/$name"
  then
    echo "  $name: not what forms/test/expected/$name holds"
    bad=$((bad + 1))
  fi
done < forms/test/cases.txt
group "$n cases write what is expected" $bad

# 2. A text that breaks a rule.
bad=0
if sh forms/forms.sh count forms/test/bad.txt > "$t/out" 2> "$t/err"
then
  echo "  forms/test/bad.txt: accepted"
  bad=1
elif ! grep -q -F -e 'forms/test/bad.txt: form 3: ' "$t/err"
then
  echo "  forms/test/bad.txt: expected form 3: $(cat "$t/err")"
  bad=1
fi
group "a text that breaks a rule is rejected at the form that fails" $bad

# 3. range and count read as the canonicaliser does.
n=0
bad=0
for f in spec/ground.txt spec/example/statements.txt spec/example/proofs.txt checks/expected/facts.txt \
  checks/expected/edge.txt canonicaliser/canonicaliser.core
do
  n=$((n + 1))
  count=$(sh forms/forms.sh -p canonicaliser/package.core count "$f")
  sh forms/forms.sh -p canonicaliser/package.core range 1 "$count" "$f" > "$t/range"
  if ! sh canonicaliser/canonicalise.sh -p canonicaliser/package.core "$f" | cmp -s - "$t/range"
  then
    echo "  $f: the forms from 1 to $count are not its canonical text"
    bad=$((bad + 1))
  fi
done
group "the forms of $n files, by range, are their canonical text" $bad

# 4. The compiled forms tool and the forms tool on the runner.
n=0
bad=0
{
  cat forms/test/cases.txt
  echo "bad count forms/test/bad.txt"
  echo "ground range 1 999999 spec/ground.txt"
} > "$t/all-cases"
while read -r name arguments
do
  n=$((n + 1))
  sh forms/forms.sh $arguments > "$t/compiled" 2> "$t/compiled.err"
  compiled=$?
  TOOLS_ON_RUNNER=1 sh forms/forms.sh $arguments > "$t/runner" 2> "$t/runner.err"
  runner=$?
  if [ $compiled -ne $runner ] || ! cmp -s "$t/compiled" "$t/runner" \
    || ! cmp -s "$t/compiled.err" "$t/runner.err"
  then
    echo "  $name: the compiled forms tool and the runner differ"
    bad=$((bad + 1))
  fi
done < "$t/all-cases"
group "the compiled forms tool writes what the runner writes on $n cases" $bad

if [ $failed -eq 0 ]
then
  echo "all forms tests passed"
else
  echo "some forms tests failed"
  exit 1
fi
