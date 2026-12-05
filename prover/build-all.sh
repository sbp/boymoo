#!/bin/sh
# Certify and export every book of the prover.  From the root of the
# repository, after sh export/run.sh:
#
#     sh prover/build-all.sh
#
# It runs sh prover/build.sh, then sh prover/SET/build.sh for the ten other
# sets, PROVER_BUILD_JOBS (4) at a time, each writing its output to
# build/prover/build-SET.log, then sh prover/driver/build.sh.  The sets
# start in the order of the time each takes to certify from nothing,
# longest first, so that the longest, h2, never waits for a free slot.  It
# stops at the first failure and ends with "All prover books are built."
# when every build succeeds.  With BOYMOO_SCRATCH set, the logs of the sets
# go to that directory instead.

set -u
jobs=${PROVER_BUILD_JOBS:-4}
case $jobs in
  ''|0*|*[!0-9]*)
    echo 'prover/build-all.sh: PROVER_BUILD_JOBS must be a positive integer' >&2
    exit 2 ;;
esac
logs=build/prover
if [ -n "${BOYMOO_SCRATCH-}" ]
then
  logs=${BOYMOO_SCRATCH%/}
fi
mkdir -p build/prover "$logs"

# No other script writes build/prover/ while this one runs: it holds the
# directory's lock (export/lock.sh), under which the builds it runs go on.
. export/lock.sh
lock_directory build/prover
trap 'unlock_directory build/prover' 0
trap 'exit 1' HUP INT TERM

sh prover/build.sh || exit 1
sets='h2 t3 t2 b1 b2 h4 h3 t4 h1 l1'
build_set='
    if ! sh "prover/$1/build.sh" > "$0/build-$1.log" 2>&1
    then
        echo "prover/build-all.sh: sh prover/$1/build.sh failed; see $0/build-$1.log" >&2
        exit 255
    fi'
if [ "$jobs" -eq 1 ]; then
    for set in $sets; do
        sh -c "$build_set" "$logs" "$set" || exit 1
    done
else
    printf '%s\n' $sets | xargs -P "$jobs" -n 1 sh -c "$build_set" "$logs" || exit 1
fi
sh prover/driver/build.sh || exit 1
echo 'All prover books are built.'
