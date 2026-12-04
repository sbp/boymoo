#!/bin/sh
# Runs light-to-core on the small test programs of bootstrap/test/light-cases/
# and checks what it writes. From the root of the repository, after
# sh bootstrap/test/light-build.sh ROOT:
#
#   sh bootstrap/test/light-cases.sh ROOT
#
# ROOT is the directory that holds canonicaliser/ (. from the root of the
# repository). Two kinds of case:
#
#   NAME.lisp      an ACL2 Light book, after NAME.lsp, its defpkg forms, if
#                  there is one; with NAME.expected, the program text that
#                  ACL2's exporter gives for it
#                  (bootstrap/test/light-expect.sh). The canonical program
#                  records must agree, with allowance for ACL2's admission
#                  declarations.
#   NAME.bad       a text that is not ACL2 Light, with NAME.report, the
#                  report that light-to-core must write for it, byte for
#                  byte.
#
# The compiled light-to-core, WORK/light-to-core.native, runs
# each case; its outputs go into WORK/cases/. It prints one
# line for each case that fails and a count at the end, and exits with
# status 1 if any case fails. The canonicaliser of ROOT runs under
# BOYMOO_SUITE, so that it builds nothing outside this directory.
#
# WORK is the directory of the working files of these tests, which
# bootstrap/test/light-work.sh gives: build/light-to-core/ when the script
# is run by hand.

set -eu

. bootstrap/test/light-work.sh

if [ $# -ne 1 ]
then
  echo "usage: sh bootstrap/test/light-cases.sh ROOT" >&2
  exit 2
fi
root=$1
here=$(pwd)
cases=bootstrap/test/light-cases
dir=$work/cases
scratch=$work/scratch
program=$work/light-to-core.native
mkdir -p "$dir" "$scratch"

passed=0
failed=0

for input in "$cases"/*.lisp
do
  name=$(basename "$input" .lisp)
  if [ -f "$cases/$name.lsp" ]
  then
    cat "$cases/$name.lsp" "$input" > "$dir/$name.light"
  else
    cat "$input" > "$dir/$name.light"
  fi
  status=0
  "$program" < "$dir/$name.light" > "$dir/$name.output" || status=$?
  if [ "$status" -eq 0 ] \
    && (
      cd "$root"
      BOYMOO_SUITE=1 BOYMOO_SCRATCH=$scratch sh canonicaliser/canonicalise.sh "$dir/$name.output"
    ) > "$dir/$name.canonical" \
    && { cmp -s "$dir/$name.canonical" "$cases/$name.expected" ||
         python3 -B bootstrap/test/light-definitions.py "$dir/$name.canonical" "$cases/$name.expected"; }
  then
    passed=$((passed + 1))
  else
    failed=$((failed + 1))
    echo "light-cases.sh: $name: the output is not $cases/$name.expected (status $status; see $dir/$name.output)"
  fi
done

for input in "$cases"/*.bad
do
  if [ ! -f "$input" ]
  then
    continue
  fi
  name=$(basename "$input" .bad)
  status=0
  "$program" < "$input" > "$dir/$name.output" || status=$?
  if [ "$status" -eq 0 ] && cmp -s "$dir/$name.output" "$cases/$name.report"
  then
    passed=$((passed + 1))
  else
    failed=$((failed + 1))
    echo "light-cases.sh: $name: the report is not $cases/$name.report (status $status; see $dir/$name.output)"
  fi
done

echo "light-cases.sh: $passed cases passed, $failed failed"
if [ "$failed" -ne 0 ]
then
  exit 1
fi
