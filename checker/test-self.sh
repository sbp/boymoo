#!/bin/sh
# The tests that the checker is written in ACL2 Core, from the root of the
# repository:
#
#   sh checker/test-self.sh
#
# They are those of checker/test.sh: every function called in the define
# statements of the checker's exported statements is a primitive, a
# function of the ground theory, one of its library or one of its own
# (checker/closed.py); and its own statements, with its library as the
# library and a skip for each obligation (checker/skips.py), give the
# provisional verdict that counts those skips and the library's
# definitions, both on the reference runner and inside ACL2, with the same
# functions (checker/acl2-check.sh).  It prints a line for each test and a
# last line that says whether all passed, and exits with status 1 if any
# failed.  It writes what it ran and what each gave to BOYMOO_SCRATCH, or
# to build/checker/test-self/.  It first builds the runner, or uses the one
# that RUNNER names, and the checker, with checker/build.sh; under the
# commit suite (suite/README.md), which sets BOYMOO_SUITE, the suite has
# built them.  It needs acl2 and python3.

export LC_ALL=C

work=${BOYMOO_SCRATCH:-build/checker/test-self}
work=${work%/}
mkdir -p "$work/q" || exit 2
: > "$work/empty"

if [ -z "${BOYMOO_SUITE-}" ]
then
  if [ -z "${RUNNER-}" ]
  then
    make -s -f runner/Makefile > /dev/null || exit 2
  fi
  sh checker/build.sh || exit 2
fi
RUNNER=${RUNNER:-build/runner/boymoo-run}

statements=build/checker/checker.statements
library=build/checker/library.statements
failed=0

if closed=$(python3 checker/closed.py spec/ground.txt "$library" "$statements")
then
  echo "checker/closed.py: $closed"
else
  echo "checker/closed.py: FAILED, $closed"
  failed=1
fi

# The number of forms of the files $@, read with checks/reader.py with the
# packages of spec/ground.txt and the checker's statements.
forms() {
  python3 - "$statements" "$@" <<'PY'
import sys
sys.path.insert(0, "checks")
import reader
texts = [open(path, "rb").read() for path in sys.argv[1:]]
packages = reader.packages_of(open("spec/ground.txt", "rb").read(), texts[0])
print(sum(len(reader.forms(text, packages)) for text in texts[1:]))
PY
}

python3 checker/skips.py "$library" "$statements" > "$work/self.proofs" || failed=1
python3 checker/skips.py "$work/empty" "$library" > "$work/library.proofs" || failed=1
skips=$(forms "$work/self.proofs")
given=$(forms "$work/library.proofs")
expected="provisional skipped $skips assumed 0 given-definitions $given given-facts 0"

. checker/quote.sh
quote spec/ground.txt > "$work/q/ground"
quote "$library" > "$work/q/library"
quote "$statements" > "$work/q/statements"
quote "$work/self.proofs" > "$work/q/proofs"
quote "$work/empty" > "$work/q/library-proofs"
v=$(run_check "$work/q/ground" "$work/q/library" "$work/q/statements" "$work/q/proofs" \
  "$work/q/library-proofs" | sed -n 1p)
if [ "$v" = "$expected" ]
then
  echo "the checker on its own statements, on the runner: $v"
else
  echo "the checker on its own statements, on the runner: FAILED, expected \"$expected\", gave \"$v\""
  failed=1
fi

v=$(sh checker/acl2-check.sh "$library" "$statements" "$work/self.proofs" "$work/empty")
if [ "$v" = "$expected" ]
then
  echo "the checker on its own statements, in ACL2: $v"
else
  echo "the checker on its own statements, in ACL2: FAILED, expected \"$expected\", gave \"$v\""
  failed=1
fi

if [ $failed -eq 0 ]
then
  echo "all tests of the checker in ACL2 Core passed"
else
  echo "some tests of the checker in ACL2 Core FAILED"
  exit 1
fi
