#!/bin/sh
# Build the structured proof compiler with Boymoo's compiled tools alone.
# Run it from the root of the repository:
#
#   sh structured/build.sh [--entry ENTRY] [--name NAME] [--only BOOKS] [BOOK ...]
#
# The program text is structured/src/package.lsp, then the checker's Core
# sources in the order of `sh checker/build.sh --sources`, then the books
# of structured/src/ORDER, in that order, then the extra BOOKs (tests,
# for example). With --only, BOOKS is a list of names of ORDER separated
# by commas, such as kernel.lisp,builders.lisp, and only those books of
# ORDER are taken. Each book's `(in-package` is written
# `(ACL2::in-package`, since the checker's files leave BOYMOO-CHECKER
# current. ENTRY, by default BOYMOO-STRUCTURED::MAIN, is the function
# that takes the whole of standard input as one string and returns the
# string to write. The executable is build/structured/bin/NAME.native,
# NAME being `compiler` by default. Its heap is bounded: each of the
# collector's two spaces holds STRUCTURED_HEAP_LIMIT mebibytes, 512 by
# default (the HEAP-LIMIT event of compiler/README.md), so that a
# runaway stops with status 3 near 1 GiB instead of growing.
#
# The translator from ACL2 Light to ACL2 Core is
# build/structured/bin/light-to-core.native, compiled from
# bootstrap/light-to-core.core by build/compiler/compiler-2 when it is
# missing or older than either.
# Builds take the lock build/structured/bin/lock, so that only one runs
# at a time; a build waits for the lock for at most ten minutes.

set -eu
export LC_ALL=C
usage() {
  echo 'usage: sh structured/build.sh [--entry ENTRY] [--name NAME] [--only BOOKS] [BOOK ...]' >&2
  exit 2
}

entry=BOYMOO-STRUCTURED::MAIN
name=compiler
only=
heap=${STRUCTURED_HEAP_LIMIT:-512}
case $heap in
  ''|*[!0-9]*)
    echo 'build.sh: STRUCTURED_HEAP_LIMIT must be a number of mebibytes' >&2
    exit 2
    ;;
esac
while [ "$#" -gt 0 ]
do
  case $1 in
    --only)
      [ "$#" -ge 2 ] || usage
      only=,$2,
      shift 2
      ;;
    --entry)
      [ "$#" -ge 2 ] || usage
      entry=$2
      shift 2
      ;;
    --name)
      [ "$#" -ge 2 ] || usage
      name=$2
      shift 2
      ;;
    -*)
      usage
      ;;
    *)
      break
      ;;
  esac
done
[ -f structured/src/ORDER ] && [ -f checker/build.sh ] || {
  echo 'build.sh: run from the root of the repository' >&2
  exit 2
}
compiler=build/compiler/compiler-2
base=bootstrap/light-to-core.core
out=build/structured/bin
translator=$out/light-to-core.native
lock=$out/lock
[ -x "$compiler" ] || {
  echo "build.sh: missing $compiler" >&2
  exit 1
}
. compiler/target.sh
need_machine_target structured/build.sh
mkdir -p "$out"
waited=0
until mkdir "$lock" 2>/dev/null
do
  [ "$waited" -lt 600 ] || {
    echo "build.sh: $lock is still held after ten minutes" >&2
    exit 1
  }
  sleep 5
  waited=$((waited + 5))
done
work=$(mktemp -d "$out/build.XXXXXX")
release() {
  rm -rf "$work"
  rmdir "$lock"
}
trap release 0
trap 'exit 1' HUP INT TERM

if [ ! -x "$translator" ] || [ "$base" -nt "$translator" ] || [ "$compiler" -nt "$translator" ]
then
  {
    cat "$base"
    target_statement "$machine"
  } > "$work/translator.program"
  timeout 600 "$compiler" < "$work/translator.program" > "$work/translator"
  [ -s "$work/translator" ] || {
    echo 'build.sh: the compiler wrote no translator' >&2
    exit 1
  }
  chmod +x "$work/translator"
  mv "$work/translator" "$translator"
fi

books=
while read -r book
do
  if [ -n "$only" ]
  then
    case $only in
      *",$book,"*)
        ;;
      *)
        continue
        ;;
    esac
  fi
  [ -f "structured/src/$book" ] || {
    echo "build.sh: structured/src/ORDER names $book, which does not exist" >&2
    exit 1
  }
  books="$books structured/src/$book"
done < structured/src/ORDER
checker=$(sh checker/build.sh --sources)
{
  sed -e 's/^(in-package /(ACL2::in-package /' structured/src/package.lsp
  printf '\n'
  for f in $checker
  do
    cat "$f"
    printf '\n'
  done
  for f in $books "$@"
  do
    sed -e 's/^(in-package /(ACL2::in-package /' "$f"
    printf '\n'
  done
} > "$work/light"
timeout 600 "$translator" < "$work/light" > "$work/core"
if head -c 6 "$work/core" | grep -q '^!form'
then
  cat "$work/core" >&2
  exit 1
fi
{
  cat "$work/core"
  entry_statement "$entry"
  printf '(ACL2::table ACL2::BOYMOO-PROGRAM KEYWORD::HEAP-LIMIT %s)\n' "$heap"
  target_statement "$machine"
} > "$work/program"
timeout 600 "$compiler" < "$work/program" > "$work/executable"
[ -s "$work/executable" ] || {
  echo 'build.sh: the compiler wrote no executable' >&2
  exit 1
}
chmod +x "$work/executable"
mv "$work/executable" "$out/$name.native"
echo "$out/$name.native"
