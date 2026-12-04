#!/bin/sh
# Builds the compiled checker, build/compiler/checker.  From the root of the
# repository:
#
#     sh compiler/build-checker.sh
#     COMPILER=EXECUTABLE sh compiler/build-checker.sh
#
# It has checker/build.sh build the checker; has ACL2 certify
# compiler/checker-entry.lisp beside the checker's books, and the exporter
# export it; writes the compiler's input, the program text of the checker
# and of its entry and then the target statement for this machine
# (compiler/target.sh), to build/compiler/checker-test/checker.input; and
# compiles that input, printing the time of the compilation.
#
# COMPILER chooses the compiler. With COMPILER unset or empty, the
# compiler build/compiler/compiler-2 compiles the input, and the script
# first runs sh compiler/bootstrap.sh when that executable is missing or
# older than a book of the compiler. With COMPILER set to another compiled
# compiler, that executable compiles the input as it stands.
#
# Under the commit suite (suite/README.md), which sets BOYMOO_SUITE, the
# suite's jobs checker.build and compiler.bootstrap build the checker and
# the compiler first, so this script runs neither checker/build.sh's build
# nor compiler/bootstrap.sh, and writes its working files under
# BOYMOO_SCRATCH in place of build/compiler/checker-test.
set -eu
. compiler/target.sh
need_machine_target compiler/build-checker.sh

compiler=${COMPILER-}
if [ -n "$compiler" ]; then
    if [ ! -x "$compiler" ]; then
        echo "compiler/build-checker.sh: COMPILER names no executable: $compiler" >&2
        exit 2
    fi
    case $compiler in */*) ;; *) compiler=./$compiler ;; esac
fi

export LC_ALL=C
work=build/compiler/checker-test
if [ -n "${BOYMOO_SUITE-}" ] && [ -n "${BOYMOO_SCRATCH-}" ]
then
  work=${BOYMOO_SCRATCH%/}
fi
acl=build/checker/acl2
book=$acl/checker-entry
exported=build/export/books/$book
mkdir -p "$work/tmp"
case $work in
  /*)
    TMPDIR=$work/tmp
    ;;
  *)
    TMPDIR=$PWD/$work/tmp
    ;;
esac
export TMPDIR

sh checker/build.sh
if [ -z "$compiler" ] && [ -n "${BOYMOO_SUITE-}" ]
then
  compiler=build/compiler/compiler-2
fi
if [ -z "$compiler" ]; then
    compiler=build/compiler/compiler-2
    stale=
    [ -x "$compiler" ] || stale=1
    for source in compiler/*.lisp compiler/proofs/rega-check.lisp compiler/package.lsp; do
        case $source in *checker-entry.lisp|*prover-entry.lisp) continue ;; esac
        [ ! "$source" -nt "$compiler" ] || stale=1
    done
    [ -z "$stale" ] || sh compiler/bootstrap.sh
fi

# The checker build holds the directory lock while certifying its books.
# Hold it for the entry book and executable as well.
. export/lock.sh
lock_directory build/checker
if ! cmp -s compiler/checker-entry.lisp "$book.lisp" ||
   [ ! -f "$book.cert" ] || [ "$acl/check.cert" -nt "$book.cert" ]; then
    cp compiler/checker-entry.lisp "$book.lisp"
    rm -f "$book.cert"
    (cd "$acl" &&
        printf '(ld "package.lsp")\n(certify-book "checker-entry" 1)\n(good-bye)\n' |
            acl2 > checker-entry.out 2>&1)
fi
if [ ! -f "$book.cert" ]; then
    echo "ACL2 did not certify the entry book. See $book.out" >&2
    exit 2
fi

if [ ! -s "$exported.program" ] || [ "$book.cert" -nt "$exported.program" ] ||
  [ build/export/acl2/canon.cert -nt "$exported.program" ] ||
  [ export/export.lsp -nt "$exported.program" ] || [ export/readback.lsp -nt "$exported.program" ] ||
  [ spec/ground.txt -nt "$exported.program" ]
then
    sh export/book.sh "$book"
fi
. compiler/readback.sh
if [ ! -s "$exported.program" ] || ! readback_agrees "$exported.readback"
then
    echo "The export of the entry book failed. See $exported.log" >&2
    exit 2
fi

# The export contains the checker, its proof context and its entry.
{
  cat "$exported.program"
  entry_statement BOYMOO::CHECKER-ENTRY
  target_statement "$machine"
} > "$work/checker.input"

time -p "$compiler" < "$work/checker.input" > "$work/checker"
chmod +x "$work/checker"
mv "$work/checker" build/compiler/checker
unlock_directory build/checker
