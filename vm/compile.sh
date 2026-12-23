# sh vm/compile.sh --core [ENTRY] < PROGRAM > MODULE
# sh vm/compile.sh ENTRY BOOK... > MODULE
#
# Compile a program in ACL2 Core, or books in ACL2 Light, to a Kestrel
# module. ENTRY names the function that the module runs. A program that
# states its own needs none. Run from the root of the repository. The first
# run makes the tools from the seed (vm/bootstrap.sh). A text in which the
# translator or the compiler finds a fault is refused with a message and
# status 1.
set -eu
. vm/native/tools.sh
usage() {
  echo 'usage: sh vm/compile.sh --core [ENTRY] < PROGRAM, or sh vm/compile.sh ENTRY BOOK...' >&2
  exit 2
}
case ${1-} in
  --core) [ $# -le 2 ] || usage ;;
  *) [ $# -ge 2 ] || usage ;;
esac
need_tools
work=$(mktemp -d build/vm/compile.XXXXXX)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# Run a compiled program. Its report of instructions and bytes shows only
# if it fails.
quiet() {
  what=$1
  shift
  "$@" 2> "$work/report" || {
    echo "vm/compile.sh: status $? from $what" >&2
    cat "$work/report" >&2
    exit 1
  }
}

if [ "$1" = --core ]
then
  entry=${2-}
  set --
else
  entry=$1
  shift
  need_light
  sh bootstrap/join-books.sh "$@" > "$work/books"
  quiet "the translator from ACL2 Light" run "$tools/light" < "$work/books" > "$work/core"
  # The translator reports an error as a line that begins with "!".
  first=
  read -r first < "$work/core" || :
  case $first in
    '!'*)
      cat "$work/core" >&2
      exit 1
      ;;
  esac
  set -- "$work/core"
fi
{
  world
  cat "$@"
  if [ -n "$entry" ]
  then
    printf '\n(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::ENTRY (COMMON-LISP::QUOTE %s))\n' "$entry"
  fi
} > "$work/program"
quiet "the compiler" run "$tools/compiler" < "$work/program" > "$work/module"
# The compiler reports a fault as a line that begins with "!".
first=
read -r first < "$work/module" || :
case $first in
  '!'*)
    printf 'vm/compile.sh: %s\n' "${first#!}" >&2
    exit 1
    ;;
esac

# A call of an undefined function compiles to a trap, which refuses, and so
# does an entry that is not defined.
{
  read -r counts && read -r nil && read -r true && read -r function && read -r row
} < "$work/module" || {
  echo 'vm/compile.sh: the compiler wrote no module' >&2
  exit 1
}
if [ "$counts $function $row" = 'kestrel 1 2 0 1 fn 1 1 1 trap' ]
then
  echo "vm/compile.sh: warning: the program always refuses. Its entry${entry:+ $entry} is not defined, or calls a function that is not." >&2
fi
cat "$work/module"
