#!/bin/sh
# Run the driver and all eleven tactic tables from the repository root.
# PROVER_TEST_JOBS sets the number of tactic tables to run at a time.
# The per-table output is written to build/prover/test-SET.log.

set -u
jobs=${PROVER_TEST_JOBS:-3}
case $jobs in
    ''|0*|*[!0-9]*) exit 2 ;;
esac
if [ "$#" -ne 0 ]; then
    printf '%s\n' 'Usage: sh prover/test-all.sh' >&2
    exit 2
fi
logs=${BOYMOO_SCRATCH:-build/prover}
mkdir -p "$logs" || exit 2
status=0

run_table='
    logs=$1 set=$2
    case $set in t1) script=prover/test.sh ;; *) script=prover/$set/test.sh ;; esac
    log=$logs/test-$set.log
    result=0
    sh "$script" > "$log" 2>&1 || result=$?
    printf "%s: %s\n" "$set" "$(tail -n 1 "$log")"
    exit "$result"
'

sh -c "$run_table" sh "$logs" driver || status=1
sets='h2 t1 t4 t2 b2 h4 b1 h1 t3 h3 l1'
if [ "$jobs" = 1 ]; then
    for set in $sets; do
        sh -c "$run_table" sh "$logs" "$set" || status=1
    done
else
    printf '%s\n' $sets | xargs -P "$jobs" -n 1 sh -c "$run_table" sh "$logs" || status=1
fi
if [ "$status" -eq 0 ]; then
    printf '%s\n' 'All prover tests passed.'
else
    printf '%s\n' 'Some prover tests failed.'
fi
exit "$status"
