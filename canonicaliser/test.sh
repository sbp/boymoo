#!/bin/sh
# The tests of the canonicaliser.  From the root of the repository:
#
#   sh canonicaliser/test.sh
#
# It runs canonicaliser/canonicalise.sh, which runs the compiled
# canonicaliser, and checks that:
#
#   1. each text canonicaliser/test/accept/NAME.txt gives the canonical text
#      NAME.canonical, with the file NAME.p, if there is one, named by -p, and
#      each word of the file NAME.w, if there is one, named by -w; and that
#      NAME.canonical canonicalises to itself;
#   2. each text canonicaliser/test/reject/NAME.txt is rejected, and the form
#      that fails is the one whose number NAME.form holds;
#   3. the canonicaliser's own source canonicalises to a text which, run as
#      the canonicaliser, gives the same canonical text of that source;
#   4. the files of the repository in the format that their writers write as
#      canonical text canonicalise to themselves: spec/ground.txt,
#      spec/example/, checks/expected/, compiler/bench/*.program and
#      compiler/test-symbols.txt;
#   5. the inputs of each case of checker/cases and checker-js/cases whose
#      verdict is accepted or provisional canonicalise, the library, the
#      library's proofs, the statements and the proofs in that order, each
#      with the package statements of those before it in force, to a text
#      that canonicalises to itself;
#   6. the compiled canonicaliser and the canonicaliser on the reference
#      runner (TOOLS_ON_RUNNER) write the same bytes, the same errors and the
#      same status on every text of 1 and 2 and on spec/ground.txt.
#
# The reference runner is RUNNER, or build/runner/boymoo-run, which it
# builds with runner/Makefile.
#
# It prints a line for each failure and for each group, and a last line that
# says whether all passed.  It writes into build/canonicaliser/test/.

if [ -z "$RUNNER" ]
then
  RUNNER=build/runner/boymoo-run
  make -s -f runner/Makefile > /dev/null || exit 2
fi
export RUNNER

t=build/canonicaliser/test
rm -rf "$t"
mkdir -p "$t/self" || exit 2
canonicalise=canonicaliser/canonicalise.sh
failed=0

# Whether the file $1 canonicalises to itself, with any further arguments
# given to canonicalise.sh before it.
fixed() {
  f=$1
  shift
  sh "$canonicalise" "$@" "$f" > "$t/fixed" 2> "$t/fixed.err" \
    && cmp -s "$t/fixed" "$f"
}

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

# 1. Texts and their canonical text.
n=0
bad=0
for f in canonicaliser/test/accept/*.txt
do
  name=${f%.txt}
  set --
  if [ -f "$name.w" ]
  then
    for word in $(cat "$name.w")
    do
      set -- "$@" -w "$word"
    done
  fi
  if [ -f "$name.p" ]
  then
    set -- "$@" -p "$name.p"
  fi
  n=$((n + 1))
  if ! sh "$canonicalise" "$@" "$f" > "$t/out" 2> "$t/err"
  then
    echo "  $f: rejected: $(cat "$t/err")"
    bad=$((bad + 1))
  elif ! cmp -s "$t/out" "$name.canonical"
  then
    echo "  $f: not the text of $name.canonical"
    bad=$((bad + 1))
  elif ! fixed "$name.canonical" "$@"
  then
    echo "  $name.canonical: does not canonicalise to itself"
    bad=$((bad + 1))
  fi
done
group "$n texts give their canonical text" $bad

# 2. Texts that break a rule.
n=0
bad=0
for f in canonicaliser/test/reject/*.txt
do
  name=${f%.txt}
  set --
  if [ -f "$name.p" ]
  then
    set -- -p "$name.p"
  fi
  n=$((n + 1))
  form=$(cat "$name.form")
  if sh "$canonicalise" "$@" "$f" > "$t/out" 2> "$t/err"
  then
    echo "  $f: accepted"
    bad=$((bad + 1))
  elif ! grep -q -F -e "$f: form $form: " "$t/err"
  then
    echo "  $f: expected form $form: $(cat "$t/err")"
    bad=$((bad + 1))
  fi
done
group "$n texts that break a rule are rejected at the form expected" $bad

# 3. The canonicaliser on its own source, the canonical text run on the
#    reference runner.
bad=0
sh "$canonicalise" canonicaliser/package.core > "$t/self/package.core" \
  && sh "$canonicalise" -p canonicaliser/package.core canonicaliser/canonicaliser.core \
    > "$t/self/canonicaliser.core" \
  && TOOLS_ON_RUNNER=1 CANONICALISER=$t/self sh "$canonicalise" canonicaliser/package.core \
    > "$t/self/package.again" \
  && TOOLS_ON_RUNNER=1 CANONICALISER=$t/self sh "$canonicalise" -p canonicaliser/package.core \
    canonicaliser/canonicaliser.core > "$t/self/canonicaliser.again" \
  && cmp -s "$t/self/package.core" "$t/self/package.again" \
  && cmp -s "$t/self/canonicaliser.core" "$t/self/canonicaliser.again"
bad=$?
group "the canonical text of the canonicaliser's source is a fixed point of it" $bad

# 4. Files that their writers write as canonical text.
n=0
bad=0
for f in spec/ground.txt spec/example/statements.txt checks/expected/facts.txt \
  checks/expected/edge.txt compiler/bench/*.program compiler/test-symbols.txt
do
  n=$((n + 1))
  if ! fixed "$f"
  then
    echo "  $f: does not canonicalise to itself: $(cat "$t/fixed.err")"
    bad=$((bad + 1))
  fi
done
n=$((n + 1))
if ! fixed spec/example/proofs.txt -p spec/example/statements.txt
then
  echo "  spec/example/proofs.txt: does not canonicalise to itself: $(cat "$t/fixed.err")"
  bad=$((bad + 1))
fi
group "$n files of the repository canonicalise to themselves" $bad

# 5. The inputs of the cases that are admitted in full.
n=0
same=0
bad=0
for d in checker/cases/*/ checker-js/cases/*/
do
  [ -f "$d/verdict.txt" ] || continue
  verdict=$(sed -n 1p "$d/verdict.txt")
  if [ "$verdict" != accepted ] && [ "${verdict%% *}" != provisional ]
  then
    continue
  fi
  set --
  for input in library library-proofs statements proofs
  do
    if [ -f "$d$input.txt" ]
    then
      set -- "$@" "$d$input.txt"
    fi
  done
  [ $# -gt 0 ] || continue
  n=$((n + 1))
  if ! sh "$canonicalise" "$@" > "$t/case" 2> "$t/err"
  then
    echo "  $d: rejected: $(cat "$t/err")"
    bad=$((bad + 1))
  elif cat "$@" | cmp -s - "$t/case"
  then
    same=$((same + 1))
  elif ! fixed "$t/case"
  then
    echo "  $d: its canonical text does not canonicalise to itself"
    bad=$((bad + 1))
  fi
done
group "the inputs of $n cases canonicalise ($same of them to themselves)" $bad

# 6. The compiled canonicaliser and the canonicaliser on the runner.
n=0
bad=0
for f in canonicaliser/test/accept/*.txt canonicaliser/test/reject/*.txt spec/ground.txt
do
  name=${f%.txt}
  set --
  if [ -f "$name.w" ]
  then
    for word in $(cat "$name.w")
    do
      set -- "$@" -w "$word"
    done
  fi
  if [ -f "$name.p" ]
  then
    set -- "$@" -p "$name.p"
  fi
  n=$((n + 1))
  sh "$canonicalise" "$@" "$f" > "$t/compiled" 2> "$t/compiled.err"
  compiled=$?
  TOOLS_ON_RUNNER=1 sh "$canonicalise" "$@" "$f" > "$t/runner" 2> "$t/runner.err"
  runner=$?
  if [ $compiled -ne $runner ] || ! cmp -s "$t/compiled" "$t/runner" \
    || ! cmp -s "$t/compiled.err" "$t/runner.err"
  then
    echo "  $f: the compiled canonicaliser and the runner differ"
    bad=$((bad + 1))
  fi
done
group "the compiled canonicaliser writes what the runner writes on $n texts" $bad

if [ $failed -eq 0 ]
then
  echo "all canonicaliser tests passed"
else
  echo "some canonicaliser tests failed"
  exit 1
fi
