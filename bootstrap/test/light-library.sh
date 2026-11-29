#!/bin/sh
# Checks that the copies of ACL2's definitions and constants that
# light-to-core holds are ACL2's own. From the root of the repository, after
# sh bootstrap/test/light-build.sh ROOT:
#
#   sh bootstrap/test/light-library.sh ROOT
#
# ROOT is the directory that holds spec/, canonicaliser/, forms/ and
# build/export/ (. from the root of the repository). The forms of
# WORK/light-to-core.core but its last, the entry statement
# (forms.sh range), are compiled with bootstrap/test/library-entry.core in
# place of its entry, into WORK/library/library.native,
# which writes the copies as ACL2 Core text, into builtins.text,
# library.text and constants.text there. Then:
#
#   - the builtins, LB-BUILTINS, must be the define forms of spec/ground.txt,
#     in order;
#   - every define form of LB-LIBRARY must be a form of
#     build/export/library.program, the program text that ACL2's exporter
#     wrote for ACL2's library (forms.sh find);
#   - the constants, LB-CONSTANTS, must be the forms that
#     bootstrap/test/acl2-constants.sh writes from ACL2 8.7, which this
#     script runs, into WORK/data/constants.core, in order.
#
# The program is compiled by COMPILER, build/bootstrap/core-to-native.MACHINE
# (the many-pass compiler that sh bootstrap/run.sh makes on this machine)
# unless that is set, with the target statement for this machine after it;
# MACHINE is the name of this machine's target (compiler/target.sh). The
# tools of ROOT run under BOYMOO_SUITE, so that they build nothing
# outside this directory. It prints one line for each check and exits with
# status 1 if one fails.
#
# WORK is the directory of the working files of these tests, which
# bootstrap/test/light-work.sh gives: build/light-to-core/ when the script
# is run by hand.

set -eu

. bootstrap/test/light-work.sh
. compiler/target.sh
need_machine_target light-library.sh

if [ $# -ne 1 ]
then
  echo "usage: sh bootstrap/test/light-library.sh ROOT" >&2
  exit 2
fi
root=$1
here=$(pwd)
dir=$work/library
scratch=$work/scratch
mkdir -p "$dir" "$scratch"

# Runs the tool $1 of ROOT with the arguments after it, from ROOT.
tool() {
  script=$1
  shift
  (
    cd "$root"
    BOYMOO_SUITE=1 BOYMOO_SCRATCH=$scratch sh "$script" "$@"
  )
}

# The program text of light-to-core without its entry statement.
program_text() {
  count=$(tool forms/forms.sh count "$work/light-to-core.core")
  tool forms/forms.sh range 1 $((count - 1)) "$work/light-to-core.core"
}

{
  program_text
  cat bootstrap/test/library-entry.core
  printf '\n(entry BOYMOO-LIGHT::LIBRARY-TEST-TEXT)\n'
  target_statement "$machine"
} > "$dir/program.core"
${COMPILER:-build/bootstrap/core-to-native.$machine} < "$dir/program.core" > "$dir/library.native"
chmod +x "$dir/library.native"

failed=0
for kind in builtins library constants
do
  printf '%s' "$kind" | "$dir/library.native" > "$dir/$kind.text"
done

tool canonicaliser/canonicalise.sh -w define spec/ground.txt > "$dir/ground.defines"
if cmp -s "$dir/builtins.text" "$dir/ground.defines"
then
  echo "light-library.sh: the builtins are the define forms of spec/ground.txt"
else
  echo "light-library.sh: the builtins differ from the define forms of spec/ground.txt"
  failed=1
fi

count=$(tool forms/forms.sh count "$dir/library.text")
found=$(tool forms/forms.sh -p build/export/library.statements find build/export/library.program "$dir/library.text" \
  | wc -l \
  | tr -d ' ')
if [ "$found" = "$count" ]
then
  echo "light-library.sh: all $count define forms of the library are forms of build/export/library.program"
else
  echo "light-library.sh: only $found of the $count define forms of the library are forms of build/export/library.program"
  failed=1
fi

sh bootstrap/test/acl2-constants.sh "$root" "$work/data/constants.core"
if cmp -s "$dir/constants.text" "$work/data/constants.core"
then
  echo "light-library.sh: the constants are ACL2's ($work/data/constants.core)"
else
  echo "light-library.sh: the constants differ from $work/data/constants.core"
  failed=1
fi
exit $failed
