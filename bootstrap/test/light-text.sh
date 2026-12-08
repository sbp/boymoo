#!/bin/sh
# Writes an assembled ACL2 source document from the repository root.
#
#   sh bootstrap/test/light-text.sh [--files] ROOT compiler|prover|structured
#
# ROOT holds compiler/, checker/, prover/ and structured/. With --files, print the
# source paths relative to ROOT, one per line, in assembly order. The
# compiler's package and books follow compiler/build.sh --books. Set
# COMPILER_SOURCES to assemble the compiler from another book directory.
# The prover uses its package, the shared books, each tactic's books and
# the driver books. The checker Core sources precede the driver that
# includes them. The structured proof compiler uses its package
# (structured/src/package.lsp), the checker Core sources, and the books of
# structured/src/ORDER, as structured/build.sh assembles them. Each file is followed by a line feed. Inclusions of
# books already in the document are omitted.

set -eu

list_only=no
if [ "${1-}" = --files ]
then
  list_only=yes
  shift
fi

if [ $# -ne 2 ]
then
  echo "usage: sh bootstrap/test/light-text.sh [--files] ROOT compiler|prover|structured" >&2
  exit 2
fi
root=$1
component=$2

# The books named in $1 under ROOT, in directory $2.
listed() {
  sed "s|^|$2/|; s|\$|.lisp|" "$root/$1"
}

files() {
  case $component in
    compiler)
      echo compiler/package.lsp
      books=$(cd "$root" && sh compiler/build.sh --books) || return
      for book in $books
      do
        printf 'compiler/%s.lisp\n' "$book"
      done
      ;;
    prover)
      echo prover/package.lsp
      listed prover/ORDER prover || return
      for set in t2 t3 t4 h1 h2 h3 h4 b1 b2 l1
      do
        listed "prover/$set/ORDER" "prover/$set" || return
      done
      driver_books=$(listed prover/driver/ORDER prover/driver) || return
      for book in $driver_books
      do
        if [ "$book" = prover/driver/driver.lisp ]
        then
          (cd "$root" && sh checker/build.sh --sources) || return
        fi
        printf '%s\n' "$book"
      done
      echo compiler/prover-entry.lisp
      ;;
    structured)
      echo structured/src/package.lsp
      (cd "$root" && sh checker/build.sh --sources) || return
      sed 's|^|structured/src/|' "$root/structured/src/ORDER" || return
      ;;
    *)
      echo "light-text.sh: no component $component" >&2
      return 2
      ;;
  esac
}

paths=$(files)
if [ "$list_only" = yes ]
then
  printf '%s\n' "$paths"
  exit
fi

for file in $paths
do
  source=$root/$file
  if [ "$component" = compiler ] && [ -n "${COMPILER_SOURCES-}" ]
  then
    source=$COMPILER_SOURCES/${file#compiler/}
  fi
  if [ ! -f "$source" ]
  then
    echo "light-text.sh: no file $source" >&2
    exit 1
  fi
  sed -e '/^(include-book /d' -e '/^(add-include-book-dir :prover-books /d' \
    -e 's/^(in-package /(ACL2::in-package /' "$source"
  printf '\n'
done
