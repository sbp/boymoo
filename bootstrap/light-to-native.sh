#!/bin/sh
# Compiles a program of ACL2 Light into an executable for this machine.
# From the root of the repository:
#
#   sh bootstrap/light-to-native.sh [-e ENTRY] [-o EXECUTABLE] FILE...
#
# The FILEs, which bootstrap/join-books.sh joins in the order given, are the
# program as one text, which is how light-to-core.core reads it (its header
# defines ACL2 Light): the program's package.lsp, if it has one, and then
# its books, each after the books it includes. A book that includes another
# which is not among them is refused. ENTRY is the program's entry
# function, written as ACL2 Core writes a symbol, with its package and in
# capitals: ACL2::MAIN unless it is given. The executable gives the entry
# its standard input as one string and writes the entry's value, a string,
# to its standard output. The script writes the executable to EXECUTABLE
# and makes it executable, or else writes it to standard output.
#
# Two programs compile the text, in the notation PROGRAM INPUT... > OUTPUT:
#
#   light-to-core.native FILE... > program.core
#   compiler program.core ENTRY-STATEMENT TARGET-STATEMENT > EXECUTABLE
#
# light-to-core.native is bootstrap/light-to-core.core compiled for this
# machine, which the script writes to build/light-to-native/ when it is
# missing or older than light-to-core.core or than the compiler. The
# compiler is the compiled many-pass compiler that need_compiler of
# compiler/target.sh chooses: the one that COMPILER names;
# build/compiler/compiler-2; or the bootstrap's
# build/bootstrap/core-to-native.MACHINE, which sh bootstrap/run.sh makes
# with no ACL2. The entry and target events are written by
# compiler/target.sh. Its working files go into a new
# directory under build/light-to-native/, which it removes.
#
# When the text is not ACL2 Light, or is one that ACL2 refuses for a reason
# that light-to-core checks, the script writes light-to-core's report to
# standard error, which counts the forms from 1 through the whole text, and
# exits with status 1. It exits with status 1 when the compiler fails too,
# and then writes no executable; and with status 2 when it is used wrongly.

set -eu
. compiler/target.sh
need_machine_target light-to-native.sh

usage() {
  echo "usage: sh bootstrap/light-to-native.sh [-e ENTRY] [-o EXECUTABLE] FILE..." >&2
  exit 2
}

entry=ACL2::MAIN
output=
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
    --)
      shift
      break
      ;;
    -*)
      usage
      ;;
    *)
      break
      ;;
  esac
done
[ $# -ge 1 ] || usage
for file
do
  if [ ! -f "$file" ]
  then
    echo "light-to-native.sh: no file $file" >&2
    exit 2
  fi
done
need_compiler light-to-native.sh

dir=build/light-to-native
mkdir -p "$dir"
work=$(mktemp -d "$dir/run.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# light-to-core.core compiled for this machine, written under a name of its
# own and renamed, so that a run that uses it meanwhile is not disturbed.
light=$dir/light-to-core.native
if [ ! -x "$light" ] || [ bootstrap/light-to-core.core -nt "$light" ] \
  || [ "$compiler" -nt "$light" ]
then
  if ! {
    cat bootstrap/light-to-core.core
    target_statement "$machine"
  } | "$compiler" > "$work/light-to-core.native"
  then
    echo "light-to-native.sh: $compiler failed on bootstrap/light-to-core.core" >&2
    exit 1
  fi
  chmod +x "$work/light-to-core.native"
  mv "$work/light-to-core.native" "$light"
fi

sh bootstrap/join-books.sh "$@" > "$work/text" || exit 1
if ! "$light" < "$work/text" > "$work/program.core"
then
  echo "light-to-native.sh: $light failed" >&2
  exit 1
fi
if [ "$(head -c 1 "$work/program.core")" = '!' ]
then
  tail -c +2 "$work/program.core" | sed 's/^/light-to-native.sh: /' >&2
  exit 1
fi

if ! {
  cat "$work/program.core"
  entry_statement "$entry"
  target_statement "$machine"
} | "$compiler" > "$work/executable" || [ ! -s "$work/executable" ]
then
  echo "light-to-native.sh: $compiler wrote no executable" >&2
  exit 1
fi

if [ -n "$output" ]
then
  chmod +x "$work/executable"
  mv "$work/executable" "$output"
else
  cat "$work/executable"
fi
