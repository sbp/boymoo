#!/bin/sh
# Writes the exported program against which light-to-core's output is
# compared. From the root of the repository:
#
#   sh bootstrap/test/light-oracle.sh ROOT COMPONENT
#
# ROOT is the directory that holds build/ (. from the root of the
# repository). COMPONENT selects a native program with its packages:
#
#   checker   build/checker/checker.program;
#   compiler  build/compiler/compiler.program;
#   prover    build/compiler/prover-build/prover.input, the ordinary input
#             that compiler/build-prover.sh assembles from the exports.
#             light-compare.sh selects the program data reachable from
#             BOYMOO-PROVER::PROVER-ENTRY in both inputs.

set -eu

if [ $# -ne 2 ]
then
  echo "usage: sh bootstrap/test/light-oracle.sh ROOT checker|compiler|prover" >&2
  exit 2
fi
root=$1
component=$2

case $component in
  checker|compiler) cat "$root/build/$component/$component.program" ;;
  prover) cat "$root/build/compiler/prover-build/prover.input" ;;
  *) echo "light-oracle.sh: no component $component" >&2; exit 2 ;;
esac
