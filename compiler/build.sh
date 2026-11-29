#!/bin/sh
# Certifies the books of the compiler and, with -x, exports the
# last one named. From the root of the repository:
#
#     sh compiler/build.sh [-d DIR] [-x] BOOK ...
#
# DIR is the build directory, build/compiler by default; the books are
# certified in DIR/acl2 in the order given, each after copying
# compiler/BOOK.lisp there. A BOOK may name a book in a subdirectory of
# compiler/, such as proofs/rega-check. A book is certified again when its
# text differs from the copy, when it has no certificate, or when a book
# before it in the list was certified again. Name every book that a book
# includes before it. With -x, the exporter exports the last book, and DIR
# receives compiler.statements, compiler.program, ground.program and
# library.statements. With no BOOK, every book of the compiler is built
# in order.
#
# Several builds can run at once when each has its own DIR. Each file it
# writes into DIR is written under a new name and then renamed, so that a
# program reading the file never sees part of it.
#
# Under BOYMOO_SUITE, which the suite of suite/README.md sets, the suite
# runs it only when an input has changed, so with -x it exports the last
# book every time.
#
# It runs before any compiled canonicaliser or forms tool can exist, so it
# sets TOOLS_ON_RUNNER, by which canonicaliser/canonicalise.sh and
# forms/forms.sh, and checker/library.sh through it, run on the reference
# runner.
set -eu
TOOLS_ON_RUNNER=1
export TOOLS_ON_RUNNER

dir=build/compiler
export_it=0
while [ $# -gt 0 ]; do
    case $1 in
        -d) dir=$2; shift 2 ;;
        -x) export_it=1; shift ;;
        -*) echo 'Usage: sh compiler/build.sh [-d DIR] [-x] BOOK ...' >&2; exit 2 ;;
        *) break ;;
    esac
done
if [ $# -eq 0 ]; then
    set -- a64 x64 read index data sha256 macos linux runtime \
        x64-runtime-memory x64-runtime-numbers x64-runtime-primitives x64-runtime \
        qir rt-qir resolve simplify lower expand opt abi isel rega \
        proofs/rega-check emit x64-emit compile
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

# An export is written again when the book or the exporter's printer,
# build/export/acl2/canon, is newer than it, and every time under
# BOYMOO_SUITE.
out=build/export/books/$acl/$top
if [ -n "${BOYMOO_SUITE-}" ] || [ "$stale" -eq 1 ] || [ ! -s "$out.program" ] ||
  [ "$acl/$top.cert" -nt "$out.program" ] || [ build/export/acl2/canon.cert -nt "$out.program" ]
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
# The canonicaliser and checker/library.sh read the forms of each text,
# whatever their layout.
sh canonicaliser/canonicalise.sh -w define spec/ground.txt > "$dir/ground.program.tmp"
mv "$dir/ground.program.tmp" "$dir/ground.program"

# With no definition, a call of hard-error or throw-nonexec-error stops,
# as in ACL2. The statements given to checker/library.sh define the two
# functions before the compiler's statements, so that the library it
# writes leaves out their definitions.
lib=$dir/library.statements
{
  printf '%s\n' \
    '(define COMMON-LISP::NIL (ACL2::HARD-ERROR (ACL2::CTX ACL2::STR ACL2::ALIST) (COMMON-LISP::QUOTE COMMON-LISP::NIL)))' \
    '(define COMMON-LISP::NIL (ACL2::THROW-NONEXEC-ERROR (ACL2::FN ACL2::ACTUALS) (COMMON-LISP::QUOTE COMMON-LISP::NIL)))'
  cat "$out.statements"
} > "$dir/library-needs.statements.tmp"
mv "$dir/library-needs.statements.tmp" "$dir/library-needs.statements"
sh checker/library.sh spec/ground.txt "$dir/library-needs.statements" \
  build/export/library.statements "$lib.tmp"
mv "$lib.tmp" "$lib"
unlock_directory "$dir"
