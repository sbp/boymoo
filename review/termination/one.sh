#!/bin/sh
# The comparison of review/termination/README.md for one target, from the
# root of the repository:
#
#     sh review/termination/one.sh NAME
#
# NAME is :library, for the ground theory and ACL2's built-in library, or
# the name of a book as export/books.txt gives it: one of ACL2's
# distributed books, or a book of this repository certified into build/
# (a name that begins with build/), whose statements export/book.sh wrote.  It writes, under
# build/termination/, NAME.txt, a line for each definition, NAME.measures,
# the measure and relation of each function from ACL2's world, and
# NAME.log, what ACL2 printed.  review/termination/run.sh calls it.  With
# TERMINATION_DIR set, it writes under that directory instead, and with
# EXPORT_BOOKS_DIR set, it reads a book's statements from that directory in
# place of build/export/books/.
#
# NAME may also be :world: the run then writes library-world, the checker's
# world after the ground theory and the library, in which it reads the
# statements of every book.  With TERMINATION_WORLD naming such a file, a
# run on a book reads that world from it instead of admitting the library
# again, which gives the same world.

set -eu

if [ "$#" -ne 1 ]; then
    printf '%s\n' 'Usage: sh review/termination/one.sh NAME' >&2
    exit 2
fi

name=$1
dir=${TERMINATION_DIR:-build/termination}
exports=${EXPORT_BOOKS_DIR:-build/export/books}
world=nil
if [ -n "${TERMINATION_WORLD-}" ]
then
  world="\"$TERMINATION_WORLD\""
fi
case $name in
    :library) out=$dir/library ;;
    :world) out=$dir/library-world ;;
    *) out=$dir/books/$name ;;
esac

# No two runs write the files of one name at once: each holds its lock
# (export/lock.sh).
. export/lock.sh
lock_directory "$out"
trap 'unlock_directory "$out"' 0
trap 'exit 1' HUP INT TERM
mkdir -p "$(dirname "$out")"
rm -f "$out.txt" "$out.measures" "$out.log"
if [ "$name" = :world ]; then
    rm -f "$out"
fi

case $name in
    :library|:world) include=''; statements=nil ;;
    build/*) include="(include-book \"$name\" :uncertified-okp nil :ttags :all)"
             statements="\"$exports/$name.statements\"" ;;
    *) include="(include-book \"$name\" :dir :system :uncertified-okp nil :ttags :all)"
       statements="\"$exports/$name.statements\"" ;;
esac

sources=$(sh checker/build.sh --sources)
status=0
{
    echo '(in-package "ACL2")'
    echo '(ld "checks/version.lsp")'
    echo "(set-ld-error-action '(:exit 1) state)"
    echo "(set-inhibit-output-lst '(warning warning! observation prove proof-tree event summary history))"
    if [ -z "$include" ]; then
        echo '(f-put-global (quote tt-hi) (w state) state)'
    fi
    # A book can change the default relation or theory. Admit the
    # checker before importing the book's certified events.
    for source in $sources; do
        printf '(ld "%s" :ld-error-action :error)\n' "$source"
    done
    if [ -n "$include" ]; then
        echo '(f-put-global (quote tt-old) (w state) state)'
        printf '%s\n' "$include"
        echo '(f-put-global (quote tt-hi) (w state) state)'
    fi
    echo '(include-book "build/export/acl2/canon")'
    echo '(ld "review/termination/obligations.lisp")'
    echo '(ld "review/termination/compare.lsp")'
    echo '(set-guard-checking :none)'
    case $name in
        :library) echo "(tt-run (@ tt-hi) nil nil nil \"$out\" state)" ;;
        :world) echo "(tt-write-world \"$out\" state)" ;;
        *) echo "(tt-run (@ tt-hi) (@ tt-old) $statements $world \"$out\" state)" ;;
    esac
    echo '(good-bye)'
} | timeout 1800 sh prover/tools/acl2.sh > "$out.log" 2>&1 || status=$?
# checks/version.lsp ends ACL2 with status 3 under any version but the
# one it names.
if [ $status -eq 3 ]; then
    echo "review/termination/one.sh stopped: $(sed -n 's/^version: //p' "$out.log")" >&2
    exit 3
fi
if [ "$status" -eq 0 ]; then
    if [ "$name" = :world ]; then
        [ -s "$out" ] && exit 0
    elif [ -f "$out.measures" ] && grep -q '^functions ' "$out.txt"; then
        exit 0
    fi
fi
printf 'review/termination/one.sh: the comparison did not finish. See %s.log.\n' "$out" >&2
exit 1
