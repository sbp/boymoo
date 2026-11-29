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
    :world) out=$dir/library-world
            rm -f "$out" ;;
    *) out=$dir/books/$name ;;
esac

# No two runs write the files of one name at once: each holds its lock
# (export/lock.sh).
. export/lock.sh
lock_directory "$out"
mkdir -p "$(dirname "$out")"
rm -f "$out.txt" "$out.measures" "$out.log"

case $name in
    :library|:world) include=''; statements=nil ;;
    build/*) include="(include-book \"$name\" :uncertified-okp nil :ttags :all)"
             statements="\"$exports/$name.statements\"" ;;
    *) include="(include-book \"$name\" :dir :system :uncertified-okp nil :ttags :all)"
       statements="\"$exports/$name.statements\"" ;;
esac

{
    echo '(in-package "ACL2")'
    echo '(ld "checks/version.lsp")'
    echo "(set-inhibit-output-lst '(warning warning! observation prove proof-tree event summary history))"
    echo '(f-put-global (quote tt-old) (w state) state)'
    echo "$include"
    echo '(f-put-global (quote tt-hi) (w state) state)'
    echo '(include-book "build/checker/acl2/check")'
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
} | timeout 1800 acl2 > "$out.log" 2>&1
status=$?
# checks/version.lsp ends ACL2 with status 3 under any version but the
# one it names.
if [ $status -eq 3 ]; then
    echo "review/termination/one.sh stopped: $(sed -n 's/^version: //p' "$out.log")" >&2
    unlock_directory "$out"
    exit 3
fi
unlock_directory "$out"
exit 0
