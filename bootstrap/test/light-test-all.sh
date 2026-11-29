#!/bin/sh
# Every test of light-to-core, in order: those of light-test.sh, then the
# prover against its oracle, then the bootstrap's runs and their end-to-end
# check. From the root of the repository:
#
#   sh bootstrap/test/light-test-all.sh ROOT
#
# ROOT is the directory that holds the components' sources, the tools and
# the builds (. from the root of the repository). After light-test.sh, it
# runs light-run.sh for the prover; then bootstrap/run.sh for this
# machine's target, with COMPILER_SOURCES set to ROOT/compiler, which makes
# the bootstrap's runs into build/bootstrap/; then light-bootstrap.sh with
# ROOT/build/compiler/compiler-2 as the reference. It took 461 s on
# 2026-11-29 (time -p), most of it the two runs of run.sh that core.native
# interprets, the second of which takes up to 2 GiB. It stops at the first
# that fails, with status 1, and prints "light-test-all.sh: all passed"
# when every one passes.

set -eu

if [ $# -ne 1 ]
then
  echo "usage: sh bootstrap/test/light-test-all.sh ROOT" >&2
  exit 2
fi
root=$1

sh bootstrap/test/light-test.sh "$root"
sh bootstrap/test/light-run.sh "$root" prover
COMPILER_SOURCES=$root/compiler sh bootstrap/run.sh
sh bootstrap/test/light-bootstrap.sh "$root/build/compiler/compiler-2"
echo "light-test-all.sh: all passed"
