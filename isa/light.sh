#!/bin/sh
# Checks that a text is a program of ACL2 Light, the dialect of ACL2 that
# the header of bootstrap/light-to-core.core defines, with light-to-core
# compiled for this machine. From the root of the repository:
#
#   sh isa/light.sh [-o CORE] FILE...
#
# The FILEs, joined in the order given with a line feed after each, are the
# program as one text: isa/package.lsp, then the books, each after the
# books it includes. The script prints "accepted" and exits with status 0,
# or prints light-to-core's report, which counts the forms from 1 through
# the whole text, and exits with status 1. With -o, the ACL2 Core program
# text that light-to-core writes goes to CORE.
#
# LIGHT_TO_CORE names the compiled light-to-core. Unless it is set, the
# script uses build/light-to-native/light-to-core.native, and makes it
# first, as bootstrap/light-to-native.sh does, when it is missing or older
# than bootstrap/light-to-core.core or than the compiler, which
# need_compiler of compiler/target.sh chooses. Its working files go into a
# new directory under build/isa/, which it removes.

set -eu

usage() {
  echo "usage: sh isa/light.sh [-o CORE] FILE..." >&2
  exit 2
}

output=
if [ "${1-}" = -o ]
then
  [ $# -ge 2 ] || usage
  output=$2
  shift 2
fi
[ $# -ge 1 ] || usage
for file
do
  [ -f "$file" ] || {
    echo "isa/light.sh: no file $file" >&2
    exit 2
  }
done

mkdir -p build/isa
work=$(mktemp -d build/isa/light.XXXXXX)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

light=${LIGHT_TO_CORE-}
if [ -z "$light" ]
then
  . compiler/target.sh
  need_machine_target light.sh
  need_compiler light.sh
  light=build/light-to-native/light-to-core.native
  if [ ! -x "$light" ] || [ bootstrap/light-to-core.core -nt "$light" ] \
    || [ "$compiler" -nt "$light" ]
  then
    mkdir -p build/light-to-native
    cat bootstrap/light-to-core.core > "$work/light-to-core.core"
    target_statement "$machine" >> "$work/light-to-core.core"
    "$compiler" < "$work/light-to-core.core" > "$work/light-to-core.native"
    chmod +x "$work/light-to-core.native"
    mv "$work/light-to-core.native" "$light"
  fi
fi

sh bootstrap/join-books.sh "$@" > "$work/source.lisp"
"$light" < "$work/source.lisp" > "$work/program.core"

# The translator's answer to a text it rejects begins with an exclamation mark.
[ -s "$work/program.core" ] || {
  echo 'isa/light.sh: the translator wrote nothing' >&2
  exit 1
}
marker=$(head -c 1 "$work/program.core")
if [ "$marker" = '!' ]
then
  tail -c +2 "$work/program.core"
  exit 1
fi
if [ -n "$output" ]
then
  mv "$work/program.core" "$output"
fi
echo accepted
