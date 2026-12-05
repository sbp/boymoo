#!/bin/sh
# Certifies the books of the compiler and, with -x, exports the
# last one named. From the root of the repository:
#
#     sh compiler/build.sh [-d DIR] [-x] [BOOK ...]
#     sh compiler/build.sh --books
#
# DIR is the build directory, build/compiler by default; the books are
# certified in DIR/acl2 in the order given, each after copying
# compiler/BOOK.lisp there. A BOOK may name a book in a subdirectory of
# compiler/, such as proofs/rega-check. A book is certified again when its
# text differs from the copy, when it has no certificate, or when a book
# before it in the list was certified again. Name every book that a book
# includes before it. With -x, the exporter exports the last book, and DIR
# receives compiler.statements and compiler.program. With no BOOK, every
# book of the compiler is built in the order of inclusion from compile.lisp.
# --books prints those book names in order, one per line.
#
# Several builds can run at once when each has its own DIR. Each file it
# writes into DIR is written under a new name and then renamed, so that a
# program reading the file never sees part of it.
#
# Under BOYMOO_SUITE, which the suite of suite/README.md sets, the suite
# runs it only when an input has changed, so with -x it exports the last
# book every time.
# The export readback is inspected by the forms tool on the reference
# runner before the compiled compiler and tools are built.
set -eu
books='a64 read index qir abi isel rega emit x64-emit proofs/rega-check data
resolve simplify lower expand rt-qir opt sha256 macos linux runtime x64
x64-runtime-memory x64-runtime-numbers x64-runtime-primitives x64-runtime compile'
if [ "$#" -eq 1 ] && [ "$1" = --books ]
then
    for book in $books
    do
        printf '%s\n' "$book"
    done
    exit
fi

TOOLS_ON_RUNNER=1
export TOOLS_ON_RUNNER

dir=build/compiler
export_it=0
while [ $# -gt 0 ]; do
    case $1 in
        -d) dir=$2; shift 2 ;;
        -x) export_it=1; shift ;;
        -*) echo 'Usage: sh compiler/build.sh [-d DIR] [-x] [BOOK ...] | --books' >&2; exit 2 ;;
        *) break ;;
    esac
done
if [ $# -eq 0 ]; then
    # The repository's book names have no whitespace.
    set -- $books
    export_it=1
fi

# No other script writes DIR while this one does: it holds the
# directory's lock (export/lock.sh) to its end.
. export/lock.sh
lock_directory "$dir"

acl=$dir/acl2
mkdir -p "$acl" "$dir/tmp"
export TMPDIR="$PWD/$dir/tmp"

stale=0
if ! cmp -s compiler/package.lsp "$acl/package.lsp"; then
    cp compiler/package.lsp "$acl/package.lsp"
    stale=1
fi
cp checks/version.lsp "$acl/version.lsp"
top=
for b in "$@"; do
    if [ ! -f "compiler/$b.lisp" ]; then
        echo "compiler/build.sh: there is no compiler/$b.lisp" >&2
        exit 2
    fi
    if ! cmp -s "compiler/$b.lisp" "$acl/$b.lisp"; then
        mkdir -p "$(dirname "$acl/$b.lisp")"
        cp "compiler/$b.lisp" "$acl/$b.lisp"
        stale=1
    fi
    if [ "$stale" -eq 1 ] || [ ! -f "$acl/$b.cert" ]; then
        stale=1
        rm -f "$acl/$b.cert"
        (cd "$acl" &&
         printf '(ld "version.lsp")\n(ld "package.lsp")\n(certify-book "%s" 1)\n(good-bye)\n' "$b" |
             acl2 > "$b.out" 2>&1) || true
        if [ ! -f "$acl/$b.cert" ]; then
            echo "compiler/build.sh: ACL2 did not certify compiler/$b.lisp; see $acl/$b.out" >&2
            exit 1
        fi
    fi
    top=$b
done

[ "$export_it" -eq 1 ] || exit 0

# An export is written again when its book, startup source, or writer
# and readback code changes. The suite writes it every time.
out=${EXPORT_BOOKS_DIR:-build/export/books}/$acl/$top
if [ -n "${BOYMOO_SUITE-}" ] || [ "$stale" -eq 1 ] || [ ! -s "$out.program" ] ||
  [ "$acl/$top.cert" -nt "$out.program" ] || [ build/export/acl2/canon.cert -nt "$out.program" ] ||
  [ export/export.lsp -nt "$out.program" ] || [ export/readback.lsp -nt "$out.program" ] ||
  [ spec/ground.txt -nt "$out.program" ]
then
  sh export/book.sh "$acl/$top"
fi
. compiler/readback.sh
if [ ! -s "$out.program" ] || ! readback_agrees "$out.readback"
then
    echo "compiler/build.sh: the export failed; see $out.log" >&2
    exit 1
fi
cp "$out.statements" "$dir/compiler.statements.tmp"
mv "$dir/compiler.statements.tmp" "$dir/compiler.statements"
cp "$out.program" "$dir/compiler.program.tmp"
mv "$dir/compiler.program.tmp" "$dir/compiler.program"
unlock_directory "$dir"
