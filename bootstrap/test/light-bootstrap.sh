#!/bin/sh
# The end-to-end check of the bootstrap's last three runs. From the root of
# the repository, after sh bootstrap/run.sh has made
# build/bootstrap/core-to-native.core and core-to-native.MACHINE, MACHINE
# being the name of this machine's target (compiler/target.sh):
#
#   sh bootstrap/test/light-bootstrap.sh REFERENCE
#
# core-to-native.MACHINE, the many-pass compiler compiled from its ACL2
# Light source, is given core-to-native.core with the entry statement
# (entry BOYMOO-COMPILER::COMPILE-TEXT) and the target statement for this
# machine after it and writes compiler-1;
# compiler-1, given the same input, writes compiler-2; and compiler-2 must be
# byte for byte REFERENCE, the compiler-2 that the same compiler made from
# ACL2's export of its books (build/compiler/compiler-2 of
# compiler/bootstrap.sh). The executables are written into
# WORK/bootstrap/. It prints one line saying whether the check
# passed and exits with status 0 if it did and 1 if not.
#
# WORK is the directory of the working files of these tests, which
# bootstrap/test/light-work.sh gives: build/light-to-core/ when the script
# is run by hand.

set -eu

. bootstrap/test/light-work.sh
. compiler/target.sh
need_machine_target light-bootstrap.sh

if [ $# -ne 1 ]
then
  echo "usage: sh bootstrap/test/light-bootstrap.sh REFERENCE" >&2
  exit 2
fi
reference=$1
in=build/bootstrap
dir=$work/bootstrap
mkdir -p "$dir"

{
  cat "$in/core-to-native.core"
  printf '\n(entry BOYMOO-COMPILER::COMPILE-TEXT)\n'
  target_statement "$machine"
} > "$dir/compiler.input"

"$in/core-to-native.$machine" < "$dir/compiler.input" > "$dir/compiler-1"
chmod +x "$dir/compiler-1"
"$dir/compiler-1" < "$dir/compiler.input" > "$dir/compiler-2"
chmod +x "$dir/compiler-2"

if cmp -s "$dir/compiler-2" "$reference"
then
  echo "light-bootstrap.sh: compiler-2 is byte for byte $reference"
  exit 0
fi
echo "light-bootstrap.sh: compiler-2 differs from $reference"
exit 1
