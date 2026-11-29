#!/bin/sh
# Checks the names that the single file light-to-core.core defines and
# compiles it. From the root of the repository:
#
#   sh bootstrap/test/light-build.sh ROOT [FILE]
#
# ROOT is the directory that holds canonicaliser/ (. from the root of the
# repository); FILE is the program text of light-to-core,
# bootstrap/light-to-core.core unless it is given. FILE is copied to
# WORK/light-to-core.core, where the other tests of this
# directory read it. The check of names is bootstrap/test/defined-names.core,
# compiled after the package statements of FILE, which ROOT's canonicaliser
# picks out (run under BOYMOO_SUITE, so that it builds nothing outside this
# directory): no function may be defined twice, and every function that a
# define form after the first in-package statement defines must be a symbol
# of BOYMOO-LIGHT. Then a compiler of ACL2 Core compiles FILE into
# WORK/light-to-core.native. COMPILER names the compiler of both programs:
# build/bootstrap/core-to-native.MACHINE, the many-pass compiler that
# sh bootstrap/run.sh makes on this machine, unless that is set. MACHINE is
# the name of this machine's target, and the target statement for it
# follows each program (compiler/target.sh), so that both executables run
# here. It prints nothing when it succeeds; otherwise it writes what failed
# to standard error and exits with status 1.
#
# WORK is the directory of the working files of these tests, which
# bootstrap/test/light-work.sh gives: build/light-to-core/ when the script
# is run by hand.

set -eu

. bootstrap/test/light-work.sh
. compiler/target.sh
need_machine_target light-build.sh

if [ $# -lt 1 ] || [ $# -gt 2 ]
then
  echo "usage: sh bootstrap/test/light-build.sh ROOT [FILE]" >&2
  exit 2
fi
root=$1
file=${2:-bootstrap/light-to-core.core}
here=$(pwd)
out=$work
scratch=$out/scratch
compiler=${COMPILER:-build/bootstrap/core-to-native.$machine}
mkdir -p "$out" "$scratch"

if [ ! -x "$compiler" ]
then
  echo "light-build.sh: $compiler is missing; sh bootstrap/run.sh makes it" >&2
  exit 1
fi
if [ ! -f "$file" ]
then
  echo "light-build.sh: no file $file" >&2
  exit 1
fi
if [ "$file" != "$out/light-to-core.core" ]
then
  cp "$file" "$out/light-to-core.core.$$"
  mv "$out/light-to-core.core.$$" "$out/light-to-core.core"
fi

(
  cd "$root"
  BOYMOO_SUITE=1 BOYMOO_SCRATCH=$scratch \
    sh canonicaliser/canonicalise.sh -w package -w hidden-package "$out/light-to-core.core"
) > "$out/build-packages.core.$$"
{
  cat "$out/build-packages.core.$$"
  cat bootstrap/test/defined-names.core
  printf '\n(entry BOYMOO-LIGHT::NAMES-CHECK)\n'
  target_statement "$machine"
} > "$out/build-names.core.$$"
"$compiler" < "$out/build-names.core.$$" > "$out/build-names.native.$$"
chmod +x "$out/build-names.native.$$"
"$out/build-names.native.$$" < "$out/light-to-core.core" > "$out/names.$$"
rm -f "$out/build-packages.core.$$" "$out/build-names.core.$$" "$out/build-names.native.$$"
if [ -s "$out/names.$$" ]
then
  sed 's/^/light-build.sh: /' "$out/names.$$" >&2
  rm -f "$out/names.$$"
  exit 1
fi
rm -f "$out/names.$$"

{
  cat "$out/light-to-core.core"
  target_statement "$machine"
} | "$compiler" > "$out/light-to-core.native.$$" || {
  echo "light-build.sh: $compiler failed on $out/light-to-core.core" >&2
  exit 1
}
chmod +x "$out/light-to-core.native.$$"
mv "$out/light-to-core.native.$$" "$out/light-to-core.native"
