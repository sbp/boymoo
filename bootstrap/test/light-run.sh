#!/bin/sh
# Runs light-to-core on a component and compares its output with the
# exporter's. From the root of the repository, after
# sh bootstrap/test/light-build.sh ROOT:
#
#   sh bootstrap/test/light-run.sh ROOT COMPONENT
#
# ROOT is the directory that holds the components' sources and builds (. from
# the root of the repository); COMPONENT is checker, compiler or prover. It
# writes WORK/COMPONENT.light (bootstrap/test/light-text.sh),
# runs WORK/light-to-core.native on it into
# WORK/COMPONENT.core, printing the real time it took (time -p,
# whose report is kept in WORK/COMPONENT.time), loads that file in fresh
# ACL2 with proofs enabled (checks/admission.py), and compares it with the
# oracle (bootstrap/test/light-compare.sh). An output that
# begins with ! is light-to-core's report that the input is not ACL2 Light:
# it is written to standard error, and the script exits with status 1. It
# exits with status 0 when the output is the oracle and 1 otherwise.
#
# WORK is the directory of the working files of these tests, which
# bootstrap/test/light-work.sh gives: build/light-to-core/ when the script
# is run by hand.

set -eu

. bootstrap/test/light-work.sh

if [ $# -ne 2 ]
then
  echo "usage: sh bootstrap/test/light-run.sh ROOT checker|compiler|prover" >&2
  exit 2
fi
root=$1
component=$2
out=$work
program=$out/light-to-core.native

if [ ! -x "$program" ]
then
  echo "light-run.sh: $program is missing; sh bootstrap/test/light-build.sh ROOT makes it" >&2
  exit 1
fi
sh bootstrap/test/light-text.sh "$root" "$component" > "$out/$component.light"

status=0
output=$out/$component.core
env time -p "$program" < "$out/$component.light" > "$output" 2> "$out/$component.time" \
  || status=$?
seconds=$(sed -n 's/^real \([0-9.]*\)$/\1/p' "$out/$component.time")
echo "$component: light-to-core ran for $seconds s, status $status"
if [ "$status" -ne 0 ]
then
  grep -v '^real \|^user \|^sys ' "$out/$component.time" >&2 || true
  exit 1
fi
if [ "$(head -c 1 "$output")" = '!' ]
then
  tail -c +2 "$output" >&2
  exit 1
fi

BOYMOO_SCRATCH=$out/$component-admission \
  python3 -B checks/admission.py --timeout 900 "${output#"$PWD"/}"
sh bootstrap/test/light-compare.sh "$root" "$component" "$output"
