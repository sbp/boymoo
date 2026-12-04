#!/bin/sh
# Run from the root of the repository. Each run certifies the model in a
# new directory under build/compiler/core, or, under the commit suite
# (BOYMOO_SUITE set), in the job's own scratch directory, BOYMOO_SCRATCH.
set -eu

if [ -n "${BOYMOO_SUITE-}" ]
then
  dir=${BOYMOO_SCRATCH:?}
  dir=${dir%/}/core-test
  mkdir -p "$dir"
else
  mkdir -p build/compiler/core
  dir=build/compiler/core/test.$(date +%Y%m%d%H%M%S).$$
  mkdir "$dir"
fi
case $dir in
  /*)
    TMPDIR=$dir
    ;;
  *)
    TMPDIR=$(pwd -P)/$dir
    ;;
esac
export TMPDIR

# The reference runner is the one that RUNNER names, or else
# build/runner/boymoo-run, built here, or under the commit suite built
# by the suite's job runner.build.
if [ -n "${RUNNER-}" ]
then
  runner=$RUNNER
elif [ -n "${BOYMOO_SUITE-}" ]
then
  runner=build/runner/boymoo-run
else
  make -f runner/Makefile > "$dir/make.out"
  runner=build/runner/boymoo-run
fi
cp compiler/model/core.lisp compiler/model/package.lsp \
   compiler/model/core-test.lsp checks/version.lsp checks/canon.lisp \
   checks/canon.lsp "$dir/"

cat > "$dir/test.program" <<'PROGRAM'
(defun ACL2::CORE-LOOP (ACL2::N ACL2::ACC) (COMMON-LISP::IF (COMMON-LISP::< (COMMON-LISP::QUOTE 0) ACL2::N) (ACL2::CORE-LOOP (ACL2::BINARY-+ (COMMON-LISP::QUOTE -1) ACL2::N) (ACL2::BINARY-+ (COMMON-LISP::QUOTE 1) ACL2::ACC)) ACL2::ACC))
(defun ACL2::CORE-PLUS-ONE (ACL2::X) ((COMMON-LISP::LAMBDA (ACL2::Y) (ACL2::BINARY-+ ACL2::Y (COMMON-LISP::QUOTE 1))) ACL2::X))
(defun ACL2::CORE-REDEFINED (ACL2::X) (COMMON-LISP::QUOTE 0))
(defun ACL2::CORE-REDEFINED (ACL2::X) ACL2::X)
(defun ACL2::CORE-MBE (ACL2::X) (ACL2::RETURN-LAST (COMMON-LISP::QUOTE ACL2::MBE1-RAW) (ACL2::CORE-UNDEFINED ACL2::X) ACL2::X))
(defattach ACL2::CORE-ATTACHED ACL2::CORE-UNDEFINED)
(defattach ACL2::CORE-ATTACHED ACL2::CORE-ALIAS)
(defattach ACL2::CORE-ALIAS ACL2::CORE-PLUS-ONE)
(defattach ACL2::CORE-LENGTH COMMON-LISP::LENGTH)
PROGRAM

cat > "$dir/test.packages" <<'PACKAGES'
(defpkg "BOYMOO-CORE-VISIBLE" (COMMON-LISP::QUOTE (COMMON-LISP::CAR)))
(defpkg "BOYMOO-CORE-HIDDEN" (COMMON-LISP::QUOTE (COMMON-LISP::CAR)) COMMON-LISP::NIL COMMON-LISP::NIL COMMON-LISP::T)
PACKAGES

# The terms are given one at a time, so that each stays a term of its own
# and the script counts them; each is written followed by a line feed.
: > "$dir/values.terms"
: > "$dir/stops.terms"
values=0
stops=0
value_term() {
  printf '%s\n' "$1" >> "$dir/values.terms"
  values=$((values + 1))
}
stop_term() {
  stops=$((stops + 1))
  printf '%s\n' "$1" > "$dir/stop.$stops.term"
  printf '%s\n' "$1" >> "$dir/stops.terms"
}
value_term '(ACL2::CORE-LOOP (COMMON-LISP::QUOTE 3) (COMMON-LISP::QUOTE 4))'
value_term '(ACL2::CORE-ATTACHED (COMMON-LISP::QUOTE 7))'
value_term '(ACL2::CORE-REDEFINED (COMMON-LISP::QUOTE 9))'
value_term '(ACL2::CORE-MBE (COMMON-LISP::QUOTE 17))'
value_term '(COMMON-LISP::CAR (COMMON-LISP::QUOTE 7))'
value_term '(ACL2::BAD-ATOM<= (COMMON-LISP::QUOTE 1) (COMMON-LISP::QUOTE 2))'
value_term '(COMMON-LISP::ASH (COMMON-LISP::QUOTE 0) (COMMON-LISP::QUOTE 100000000000000000000))'
value_term '(ACL2::BINARY-LOGXOR (COMMON-LISP::QUOTE -2) (COMMON-LISP::QUOTE 3))'
value_term '(ACL2::CORE-LENGTH (COMMON-LISP::QUOTE (1 . 2)))'
value_term '(COMMON-LISP::CHAR (COMMON-LISP::QUOTE "ab") (COMMON-LISP::QUOTE -1))'
value_term '(COMMON-LISP::SUBSEQ (COMMON-LISP::QUOTE (1 . 2)) (COMMON-LISP::QUOTE 18446744073709551616) (COMMON-LISP::QUOTE COMMON-LISP::NIL))'
value_term '(ACL2::PKG-IMPORTS (COMMON-LISP::QUOTE "BOYMOO-CORE-VISIBLE"))'
value_term '(ACL2::INTERN-IN-PACKAGE-OF-SYMBOL (COMMON-LISP::QUOTE "CAR") (COMMON-LISP::QUOTE BOYMOO-CORE-VISIBLE::X))'
stop_term '(ACL2::CORE-UNDEFINED (COMMON-LISP::QUOTE 1))'
stop_term '(ACL2::PKG-WITNESS (COMMON-LISP::QUOTE ""))'
stop_term '(ACL2::PKG-IMPORTS (COMMON-LISP::QUOTE "BOYMOO-CORE-HIDDEN"))'

cat "$dir/values.terms" "$dir/stops.terms" > "$dir/queries.terms"

if ! (cd "$dir" && acl2 > acl2.out 2>&1 <<'ACL2'
(ld "version.lsp")
(ld "package.lsp")
(certify-book "core" 1 nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "core")
(ld "canon.lsp")
(ld "core-test.lsp")
(good-bye)
ACL2
) || [ ! -s "$dir/core.cert" ] || [ ! -s "$dir/model.results" ] ||
    grep -Eq 'ACL2 Error|\*\*\*\*\*\*\*\* FAILED' "$dir/acl2.out"; then
    printf 'ACL2 certification or evaluation failed. See %s/acl2.out.\n' "$dir" >&2
    exit 1
fi
printf 'ACL2 8.7 certified core.lisp in logic mode.\n'

run() {
    "$runner" -j -m 32 -p "$dir/test.packages" "$dir/test.program"
}

# The runner writes the value of each term; a stop gives the datum
# KEYWORD::NO-VALUE, as the model does.
run < "$dir/values.terms" > "$dir/runner.results"
number=1
while [ "$number" -le "$stops" ]
do
  status=0
  run < "$dir/stop.$number.term" > "$dir/stop.out" 2> "$dir/stop.err" || status=$?
  if [ "$status" -ne 1 ] || [ -s "$dir/stop.out" ] ||
    ! grep -q 'no value:' "$dir/stop.err"
  then
    printf 'Unexpected runner stop (status %s) for %s\n' "$status" "$(cat "$dir/stop.$number.term")" >&2
    cat "$dir/stop.err" >&2
    exit 1
  fi
  printf 'KEYWORD::NO-VALUE\n' >> "$dir/runner.results"
  number=$((number + 1))
done

# Both files hold data separated by whitespace. The runner reads each as
# the elements of one list, between two strings that mark its ends, and
# compares the two lists as data, so that neither file is split at line
# feeds and the layout of neither matters.
{
  printf '(COMMON-LISP::IF (COMMON-LISP::EQUAL (COMMON-LISP::QUOTE ("begin"\n'
  cat "$dir/runner.results"
  printf ' "end")) (COMMON-LISP::QUOTE ("begin"\n'
  cat "$dir/model.results"
  printf ' "end"))) (COMMON-LISP::QUOTE "agree") (COMMON-LISP::QUOTE "differ"))\n'
} > "$dir/compare.term"
run < "$dir/compare.term" > "$dir/compare.out"
. compiler/decode.sh
decode_string "$dir/compare.out" > "$dir/compare.bytes"
printf agree > "$dir/agree"
if ! cmp -s "$dir/agree" "$dir/compare.bytes"
then
  printf 'The runner and the model give different values; see %s/runner.results and %s/model.results.\n' \
    "$dir" "$dir" >&2
  exit 1
fi
printf '%s values and %s no-value stops agree with boymoo-run -j.\n' "$values" "$stops"
status=0
printf '%s\n' '(COMMON-LISP::QUOTE BOYMOO-CORE-HIDDEN::X)' |
  run > "$dir/hidden.out" 2> "$dir/hidden.err" || status=$?
[ "$status" -eq 2 ]
test ! -s "$dir/hidden.out"
grep -Fq 'a symbol of a hidden package' "$dir/hidden.err"
printf 'The runner rejects a literal symbol of a hidden package.\n'
printf 'The model distinguishes fuel exhaustion from a value of NIL.\n'
printf 'The certificate, log and results are in %s.\n' "$dir"
