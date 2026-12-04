#!/bin/sh
# Writes the ACL2 Light text of a component to standard output: its package
# files, and then its books, each after the books it includes. From the root
# of the repository:
#
#   sh bootstrap/test/light-text.sh [--files] ROOT COMPONENT
#
# ROOT is the directory that holds the components' sources, checker/,
# compiler/ and prover/ (. from the root of the repository). The books stand
# in the order in which ACL2 takes them when it includes the component's last
# book, which is the order of the events that ACL2's exporter writes: a
# book's include-book forms, and the include-book forms of the portcullis of
# its certificate, depth first, a book already taken skipped. COMPONENT is
#
#   checker   checker/package.lsp and the books of checker/build.sh, one
#             chain;
#   compiler  compiler/package.lsp and the books of compiler/bootstrap.sh in
#             the order in which ACL2 includes compile.lisp;
#   prover    prover/package.lsp and checker/package.lsp; then the books in
#             the order in which ACL2 includes compiler/prover-entry.lisp, the
#             entry of the compiled prover (compiler/build-prover.sh): the
#             books of prover/ORDER, of each set's ORDER for the sets t2, t3,
#             t4, h1, h2, h3, h4, b1, b2 and l1, in that order, those of
#             prover/driver/ (forms, worklist, prove), the books of the
#             checker, prover/driver/driver.lisp and
#             compiler/prover-entry.lisp. ACL2 8.7 gave this order on
#             2026-11-29 (the include-book-alist of its world after it
#             included the certified entry, 466 books).
#
# Each file is followed by a line feed. Its includes of books already in
# the stream are omitted. With --files, it prints the source paths
# relative to ROOT, one per line, in assembly order.

set -eu

list_only=no
if [ "${1-}" = --files ]
then
  list_only=yes
  shift
fi

if [ $# -ne 2 ]
then
  echo "usage: sh bootstrap/test/light-text.sh [--files] ROOT checker|compiler|prover" >&2
  exit 2
fi
root=$1
component=$2
if [ "$component" != checker ] && [ "$component" != compiler ] && [ "$component" != prover ]
then
  echo "light-text.sh: no component $component" >&2
  exit 2
fi

# The books of the checker, one chain.
checker_books() {
  for book in base read terms rules admit check
  do
    echo "checker/$book.lisp"
  done
}

# The books that the file $1 of ROOT lists, one name to a line, in the
# directory $2.
listed() {
  sed "s|^|$2/|; s|\$|.lisp|" "$root/$1"
}

files() {
  if [ "$component" = checker ]
  then
    echo checker/package.lsp
    checker_books
  elif [ "$component" = compiler ]
  then
    echo compiler/package.lsp
    for book in a64 read index qir abi isel rega emit x64-emit proofs/rega-check data \
      resolve simplify lower expand rt-qir opt sha256 macos linux runtime x64 \
      x64-runtime-memory x64-runtime-numbers x64-runtime-primitives x64-runtime compile
    do
      echo "compiler/$book.lisp"
    done
  else
    echo prover/package.lsp
    echo checker/package.lsp
    listed prover/ORDER prover
    for set in t2 t3 t4 h1 h2 h3 h4 b1 b2 l1
    do
      listed "prover/$set/ORDER" "prover/$set"
    done
    for book in forms worklist prove
    do
      echo "prover/driver/$book.lisp"
    done
    checker_books
    echo prover/driver/driver.lisp
    echo compiler/prover-entry.lisp
  fi
}

if [ "$list_only" = yes ]
then
  files
  exit
fi

files \
  | while read -r file
    do
      if [ ! -f "$root/$file" ]
      then
        echo "light-text.sh: no file $root/$file" >&2
        exit 1
      fi
      sed '/^(include-book /d' "$root/$file"
      printf '\n'
    done
