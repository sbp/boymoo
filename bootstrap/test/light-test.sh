#!/bin/sh
# The tests of light-to-core that take a minute or less, in order. From the
# root of the repository:
#
#   sh bootstrap/test/light-test.sh ROOT
#
# ROOT is the directory that holds the components' sources, the tools and
# the builds (. from the root of the repository). It checks and compiles
# bootstrap/light-to-core.core (light-build.sh); then it runs the small
# programs
# (light-cases.sh), checks the copies of ACL2's definitions and constants
# (light-library.sh), and compiles the checker and the many-pass compiler
# and compares each with its oracle (light-run.sh). It stops at the first
# that fails, with status 1, and prints "light-test.sh: all passed" when
# every one passes.

set -eu

if [ $# -ne 1 ]
then
  echo "usage: sh bootstrap/test/light-test.sh ROOT" >&2
  exit 2
fi
root=$1

sh bootstrap/test/light-build.sh "$root"
sh bootstrap/test/light-cases.sh "$root"
sh bootstrap/test/light-library.sh "$root"
sh bootstrap/test/light-run.sh "$root" checker
sh bootstrap/test/light-run.sh "$root" compiler
echo "light-test.sh: all passed"
