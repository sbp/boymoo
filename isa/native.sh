#!/bin/sh
# Compiles a program of ACL2 Light, such as a theory of a machine with an
# entry function, into an executable for this machine. From the root of
# the repository:
#
#   sh isa/native.sh -e ENTRY -o EXECUTABLE [-h MIB] FILE...
#
# The FILEs, joined in the order given, are the program as one text:
# isa/package.lsp, then the books, each after the books it includes. ENTRY
# is the entry function, written with its package and in capitals, such as
# BOYMOO-ISA::RV64-MAIN; it takes the executable's standard input as one
# string and gives a string, which the executable writes to its standard
# output. MIB is the size of each of the collector's two spaces in MiB,
# 1024 unless it is given (compiler/README.md, "The input and the
# executable"). A text that is not ACL2 Light gets light-to-core's report
# on standard error and status 1.
#
# isa/light.sh turns the text into ACL2 Core. COMPILER names the compiled
# compiler; unless it is set, need_compiler of compiler/target.sh chooses
# it. The target statement is the one for this machine.

set -eu

usage() {
  echo "usage: sh isa/native.sh -e ENTRY -o EXECUTABLE [-h MIB] FILE..." >&2
  exit 2
}

entry=
output=
heap=1024
while [ $# -gt 0 ]
do
  case $1 in
    -e)
      [ $# -ge 2 ] || usage
      entry=$2
      shift 2
      ;;
    -o)
      [ $# -ge 2 ] || usage
      output=$2
      shift 2
      ;;
    -h)
      [ $# -ge 2 ] || usage
      heap=$2
      shift 2
      ;;
    *)
      break
      ;;
  esac
done
if [ -z "$entry" ] || [ -z "$output" ] || [ $# -lt 1 ]
then
  usage
fi

. compiler/target.sh
need_machine_target native.sh
need_compiler native.sh

mkdir -p build/isa
work=$(mktemp -d build/isa/native.XXXXXX)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

if ! sh isa/light.sh -o "$work/program.core" "$@" > "$work/report"
then
  sed 's/^/native.sh: /' "$work/report" >&2
  exit 1
fi

{
  cat "$work/program.core"
  entry_statement "$entry"
  printf '(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::HEAP-LIMIT %s)\n' "$heap"
  target_statement "$machine"
} | "$compiler" > "$work/executable"

if [ ! -s "$work/executable" ]
then
  echo "native.sh: the compiler wrote no executable" >&2
  exit 1
fi
chmod +x "$work/executable"
mv "$work/executable" "$output"
