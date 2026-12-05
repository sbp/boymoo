#!/bin/sh
# Run the Light tests, the prover's comparison with its ACL2 export,
# the native bootstrap and its end-to-end check, in that order. From
# the root of the repository:
#
#   sh bootstrap/test/light-test-all.sh ROOT
#
# ROOT is the directory that holds the components' sources, the tools and
# the builds (. from the root of the repository). After light-test.sh, it
# runs light-run.sh for the prover; then bootstrap/run.sh for this
# machine's target, with COMPILER_SOURCES set to ROOT/compiler, which makes
# the bootstrap's runs into build/bootstrap/; then light-bootstrap.sh
# with ROOT/build/compiler/compiler-2 as the reference. It stops at the
# first failed check and prints "light-test-all.sh: all passed" when
# every check passes.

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
