#!/bin/sh
# Run every test of the prover.  From the root of the repository, after
# sh prover/build-all.sh, sh compiler/build-prover.sh,
# sh compiler/build-checker.sh and sh review/termination/run.sh:
#
#     sh prover/test-all.sh
#
# The driver's test runs first, then the tests of the eleven sets,
# PROVER_TEST_JOBS (3) at a time, the longest first.  Each test runs the
# compiled driver, build/compiler/prover, and writes its output to
# build/prover/test-SET.log, and its last line is printed.  It ends with
# "All prover tests passed." or "Some prover tests failed."

set -u
jobs=${PROVER_TEST_JOBS:-3}
case $jobs in
  ''|0*|*[!0-9]*)
    exit 2 ;;
esac
if [ "$#" -ne 0 ]
then
  printf '%s\n' 'Usage: sh prover/test-all.sh' >&2
  exit 2
fi
logs=build/prover
mkdir -p "$logs" || exit 2
status=0
sh prover/driver/test.sh > "$logs/test-driver.log" 2>&1 || status=1
echo "driver: $(tail -1 "$logs/test-driver.log")"
printf '%s\n' h2 t1 t4 t2 b2 h4 b1 h1 t3 h3 l1 \
  | xargs -P "$jobs" -n 1 sh -c '
      logs=$1 set=$2
      case $set in
        t1)
          test=prover/test.sh ;;
        *)
          test=prover/$set/test.sh ;;
      esac
      sh "$test" > "$logs/test-$set.log" 2>&1
      result=$?
      echo "$set: $(tail -1 "$logs/test-$set.log")"
      exit "$result"' sh "$logs" || status=1
if [ "$status" -eq 0 ]
then
  echo 'All prover tests passed.'
else
  echo 'Some prover tests failed.'
  exit 1
fi
