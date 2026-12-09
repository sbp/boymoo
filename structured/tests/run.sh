#!/bin/sh
# Run the conformance tests of the structured proof language
# (structured/SPEC.md). Run it from the root of the repository, after
# sh structured/build.sh:
#
#   sh structured/tests/run.sh [PATTERN]
#
# With PATTERN, only the cases whose name contains it run. The tests are:
#
# - prelude: structured/prelude/ is accepted by the compiled checker, a
#   copy with one changed operand is rejected, and a copy whose last
#   theorem is skipped gives the verdict of a given fact;
# - reference: the kernel proofs of structured/examples/ written by hand
#   are accepted;
# - examples: each source of structured/examples/ compiles, and the
#   compiled checker accepts the output;
# - accept: each source of structured/tests/accept/ compiles with the
#   options of its line "; options:", and the checker gives the verdict
#   of its line "; verdict:" (accepted when there is none);
# - trace: each example and accept source compiles to the same kernel
#   proofs with --trace as without it;
# - fail: each source of structured/tests/fail/ makes the compiler exit
#   with status 1 and report exactly the errors of its lines
#   "; expect: CLASS PROOF PATH", in that order (reports of class hole
#   are not counted).
#
# A case with NAME.library.statements (and NAME.library.proofs) uses
# them as the library; otherwise the library is empty. A case with
# NAME.macros gives the compiler those macro definitions. Outputs go to
# build/structured/tests/, or to BOYMOO_SCRATCH/tests/ if BOYMOO_SCRATCH
# is set. The script prints one line per case and a
# total, and exits with status 0 when every case passes.

set -u
export LC_ALL=C

pattern=${1-}
out=${BOYMOO_SCRATCH:-build/structured}/tests
mkdir -p "$out"
empty=$out/empty.txt
: > "$empty"
passed=0
failed=0
[ -f structured/compile.sh ] && [ -f compiler/check.sh ] || {
  echo 'run.sh: run from the root of the repository' >&2
  exit 2
}

# The compiled checker's verdict on its arguments; a first argument
# --startup-audit is passed on.
check() {
  sh compiler/check.sh "$@"
}

pass() {
  passed=$((passed + 1))
  echo "pass $1"
}

fail() {
  failed=$((failed + 1))
  echo "FAIL $1: $2"
}

selected() {
  case $1 in
    *"$pattern"*)
      return 0
      ;;
  esac
  return 1
}

# The library inputs of case FILE (without its extension): NAME.library.*
# when they exist, else empty files.
library() {
  if [ -f "$1.library.statements" ]
  then
    echo "$1.library.statements"
  else
    echo "$empty"
  fi
}

# The macro definitions BASE.macros, when there are any, else nothing.
macros() {
  if [ -f "$1.macros" ]
  then
    echo "$1.macros"
  fi
}

library_proofs() {
  if [ -f "$1.library.proofs" ]
  then
    echo "$1.library.proofs"
  else
    echo "$empty"
  fi
}

# The value of the header line "; KEY:" of FILE, or nothing.
header() {
  sed -n "s/^;;* *$2: *//p" "$1" \
    | head -n 1
}

# The compiled checker's verdict on the prelude.
prelude=structured/prelude

if selected prelude
then
  verdict=$(check "$prelude/prelude.statements" "$empty" "$empty" "$prelude/prelude.proofs")
  if [ "$verdict" = accepted ]
  then
    pass prelude
  else
    fail prelude "$verdict"
  fi

  sed 's/(4 (12 SP-AND-R (0 1 1 1) (0 1 1 2)) 1 2 2)/(4 (12 SP-AND-R (0 1 1 1) (0 1 1 2)) 1 2 1)/' \
    "$prelude/prelude.proofs" > "$out/prelude-broken.proofs"
  verdict=$(check "$prelude/prelude.statements" "$empty" "$empty" "$out/prelude-broken.proofs")
  case $verdict in
    rejected*)
      pass prelude-broken
      ;;
    *)
      fail prelude-broken "$verdict"
      ;;
  esac

  awk '/^\(by \(\(4 \(12 SP-AND-L \(0 1 1 1\) \(0 1 1 2\)\) SP-AND-I/ { print "(skip)"; exit } { print }' \
    "$prelude/prelude.proofs" > "$out/prelude-skip.proofs"
  verdict=$(check "$prelude/prelude.statements" "$empty" "$empty" "$out/prelude-skip.proofs")
  if [ "$verdict" = 'provisional skipped 0 assumed 0 given-definitions 0 given-facts 1' ]
  then
    pass prelude-skip
  else
    fail prelude-skip "$verdict"
  fi
fi

# The hand-written kernel proofs of the examples, checked after the
# prelude.
examples=structured/examples

for proofs in "$examples"/*.proofs
do
  case $proofs in
    *.library.proofs)
      continue
      ;;
  esac
  base=${proofs%.proofs}
  name=reference-$(basename "$base")
  selected "$name" || continue
  audit=
  if [ -n "$(header "$base.structured" options | grep -e --startup-audit)" ]
  then
    audit=--startup-audit
  fi
  cat "$prelude/prelude.statements" "$base.statements" > "$out/$name.statements"
  cat "$prelude/prelude.proofs" "$proofs" > "$out/$name.proofs"
  verdict=$(check $audit "$(library "$base")" "$out/$name.statements" "$out/$name.proofs" "$(library_proofs "$base")")
  if [ "$verdict" = accepted ]
  then
    pass "$name"
  else
    fail "$name" "$verdict"
  fi
done

# Sources that must compile and check: the examples and tests/accept.
for source in "$examples"/*.structured structured/tests/accept/*.structured
do
  base=${source%.structured}
  case $source in
    "$examples"/*)
      name=example-$(basename "$base")
      ;;
    *)
      name=accept-$(basename "$base")
      ;;
  esac
  selected "$name" || continue
  options=$(header "$source" options)
  expected=$(header "$source" verdict)
  expected=${expected:-accepted}
  macro_file=$(macros "$base")
  sh structured/compile.sh --check $options ${macro_file:+--macros "$macro_file"} "$(library "$base")" "$base.statements" "$source" "$(library_proofs "$base")" \
    > "$out/$name.proofs" 2> "$out/$name.report"
  status=$?
  verdict=$(sed -n 's/^check: //p' "$out/$name.report" | tail -n 1)
  if [ "$status" -eq 0 ] && [ "$verdict" = "$expected" ]
  then
    pass "$name"
  else
    fail "$name" "status $status, verdict '$verdict', expected '$expected' (see $out/$name.report)"
  fi
done

# Tracing changes no kernel proof.
for source in "$examples"/*.structured structured/tests/accept/*.structured
do
  base=${source%.structured}
  name=trace-$(basename "$base")
  selected "$name" || continue
  options=$(header "$source" options)
  macro_file=$(macros "$base")
  sh structured/compile.sh $options ${macro_file:+--macros "$macro_file"} "$(library "$base")" "$base.statements" "$source" "$(library_proofs "$base")" \
    > "$out/$name.plain" 2> /dev/null
  sh structured/compile.sh --trace $options ${macro_file:+--macros "$macro_file"} "$(library "$base")" "$base.statements" "$source" "$(library_proofs "$base")" \
    > "$out/$name.traced" 2> /dev/null
  if cmp -s "$out/$name.plain" "$out/$name.traced"
  then
    pass "$name"
  else
    fail "$name" "the kernel proofs differ with --trace (see $out/$name.plain and $out/$name.traced)"
  fi
done

# Sources that must fail with the expected errors.
for source in structured/tests/fail/*.structured
do
  base=${source%.structured}
  name=fail-$(basename "$base")
  selected "$name" || continue
  sed -n 's/^;;* *expect: *//p' "$source" \
    | tr 'A-Z' 'a-z' > "$out/$name.expected"
  macro_file=$(macros "$base")
  sh structured/compile.sh ${macro_file:+--macros "$macro_file"} "$(library "$base")" "$base.statements" "$source" "$(library_proofs "$base")" \
    > "$out/$name.proofs" 2> "$out/$name.report"
  status=$?
  sed -n 's/^[^ ]*:[0-9][0-9]*: \([a-z]*\): \([^ ]*\) \([^ :]*\)[^:]*: .*/\1 \2 \3/p' "$out/$name.report" \
    | tr 'A-Z' 'a-z' \
    | grep -v '^hole ' > "$out/$name.found"
  if [ "$status" -eq 1 ] && cmp -s "$out/$name.expected" "$out/$name.found"
  then
    pass "$name"
  else
    fail "$name" "status $status; expected $(tr '\n' ',' < "$out/$name.expected") found $(tr '\n' ',' < "$out/$name.found")"
  fi
done

echo "passed $passed, failed $failed"
[ "$failed" -eq 0 ]
