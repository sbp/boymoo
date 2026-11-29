#!/bin/sh
# Writes to standard output the program text that the exporter wrote for a
# component, which light-to-core must give for the component's ACL2 Light
# text: the package statements of the ground theory and of the component's
# defpkg forms; the define forms of the builtins and of the functions of
# ACL2's library that the component needs; and the component's own define
# forms. From the root of the repository:
#
#   sh bootstrap/test/light-oracle.sh ROOT COMPONENT
#
# ROOT is the directory that holds spec/, canonicaliser/ and the builds of
# the components (. from the root of the repository). COMPONENT is
#
#   checker   the package statements of spec/ground.txt and of
#             build/checker/checker.statements, then build/checker/
#             ground.program, library.statements and checker.program;
#   compiler  build/compiler/packages, ground.program, library.statements
#             and compiler.program, which with the entry statement make
#             build/compiler/compiler.input;
#   prover    the package statements of spec/ground.txt, of
#             build/prover/driver/export/driver.statements and of
#             build/compiler/prover-build/entry.statements, then
#             build/compiler/prover-build/program: the define forms that the
#             entry BOYMOO-PROVER::PROVER-ENTRY reaches, as
#             compiler/build-prover.sh picks them out. (Its file packages
#             also holds the packages of ACL2's library, ACL2-PC, BIB and
#             ACL2-USER, which the prover's text does not declare, so they
#             are left out.) light-compare.sh compares it with the forms of
#             the output that the same entry reaches.
#
# The package statements of the checker and the prover are picked out by the compiled
# canonicaliser of ROOT, run under BOYMOO_SUITE so that it never builds
# anything in ROOT; its temporary files go into
# WORK/scratch/.
#
# WORK is the directory of the working files of these tests, which
# bootstrap/test/light-work.sh gives: build/light-to-core/ when the script
# is run by hand.

set -eu

. bootstrap/test/light-work.sh

if [ $# -ne 2 ]
then
  echo "usage: sh bootstrap/test/light-oracle.sh ROOT checker|compiler|prover" >&2
  exit 2
fi
root=$1
component=$2
scratch=$work/scratch
mkdir -p "$scratch"

if [ "$component" = checker ]
then
  (
    cd "$root"
    BOYMOO_SUITE=1 BOYMOO_SCRATCH=$scratch \
      sh canonicaliser/canonicalise.sh -w package -w hidden-package \
      spec/ground.txt build/checker/checker.statements
  )
  printf '\n'
  for file in ground.program library.statements checker.program
  do
    cat "$root/build/checker/$file"
    printf '\n'
  done
elif [ "$component" = compiler ]
then
  for file in packages ground.program library.statements compiler.program
  do
    cat "$root/build/compiler/$file"
    printf '\n'
  done
elif [ "$component" = prover ]
then
  (
    cd "$root"
    BOYMOO_SUITE=1 BOYMOO_SCRATCH=$scratch \
      sh canonicaliser/canonicalise.sh -w package -w hidden-package \
      spec/ground.txt build/prover/driver/export/driver.statements \
      build/compiler/prover-build/entry.statements
  )
  printf '\n'
  cat "$root/build/compiler/prover-build/program"
  printf '\n'
else
  echo "light-oracle.sh: no component $component" >&2
  exit 2
fi
