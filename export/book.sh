#!/bin/sh
# Exports one book, or ACL2's built-in library, and reads the files back.
# export/run.sh calls it, from the root of the repository, as
#
#     sh export/book.sh NAME
#
# where NAME is :library, or the name of a book: one of ACL2's
# distributed books, given relative to ACL2's directory of books (for
# example std/lists/append), or a book of this repository certified into
# build/ (a name that begins with build/).  It writes, for a book, the
# files DIR/NAME.statements, .program, .aids, .notes, .readback and .log,
# where DIR is the directory EXPORT_BOOKS_DIR, build/export/books unless
# that is set; and for the library the files PREFIX.statements and so on,
# where PREFIX is EXPORT_LIBRARY, build/export/library unless that is set.
# It runs export/certify.sh first, and writes build/export/ground-fns.lsp,
# the functions that the ground theory defines, from spec/ground.txt
# (export/ground-fns.sh), when it is missing or older than spec/ground.txt.
# Under BOYMOO_SUITE, which the commit suite (suite/README.md) sets, it
# does not run export/certify.sh, since the suite's job export.certify
# certifies those books before any job that exports; ACL2 refuses to
# include a book of the exporter that has no certificate, so that a run
# fails rather than export with an uncertified one.
# Under any version of ACL2 but the one that checks/version.lsp names, it
# stops at once with status 3.  While it writes a book's files it holds
# that book's lock (export/lock.sh), so that two runs never export one book
# at once.

name=$1

# The printer, core and guard proofs, certified into
# build/export/acl2/ if they are not already.
if [ -z "$BOYMOO_SUITE" ]
then
  sh export/certify.sh --guards || exit $?
fi

# The functions that the ground theory defines, which the library leaves
# out, read from spec/ground.txt by ACL2's own reader (export/ground-fns.sh).
. export/ground-fns.sh
ground_fns || exit 1

case $name in
  :library)
    out=${EXPORT_LIBRARY:-build/export/library}
    lock=$out
    ;;
  *)
    books=${EXPORT_BOOKS_DIR:-build/export/books}
    out=${books%/}/$name
    lock=${books%/}.locks/$name
    ;;
esac

# No two runs export one book at once: each holds the book's lock
# (export/lock.sh), kept beside the directory of books, not in it.
. export/lock.sh
lock_directory "$lock"
mkdir -p "$(dirname "$out")"
rm -f "$out.statements" "$out.program" "$out.aids" "$out.notes" \
      "$out.readback" "$out.log"

# A book is included only if it has a valid certificate, so that what is
# exported is what ACL2 has certified.  A book that uses a trust tag is
# allowed, and its notes say so.
case $name in
    :library) include='' ;;
    build/*) include="(include-book \"$name\" :uncertified-okp nil :ttags :all)" ;;
    *) include="(include-book \"$name\" :dir :system :uncertified-okp nil :ttags :all)" ;;
esac

{
    echo '(in-package "ACL2")'
    echo '(ld "checks/version.lsp")'
    echo "(set-inhibit-output-lst '(warning warning! observation prove proof-tree event summary history))"
    echo '(assign bx-boot-hi (max-absolute-event-number (w state)))'
    echo "$include"
    echo '(assign bx-hi (max-absolute-event-number (w state)))'
    echo "(ld \"$ground_fns_file\")"
    echo '(include-book "build/export/acl2/canon" :uncertified-okp nil)'
    echo '(include-book "build/export/acl2/guards" :uncertified-okp nil)'
    echo '(ld "export/export.lsp")'
    # From here ACL2 prints errors, warnings and events, but no summaries,
    # whose times differ from run to run, so that two runs on the same
    # input write the same log.
    echo "(set-inhibit-output-lst '(summary))"
    echo '(set-guard-checking t)'
    case $name in
        :library)
            echo "(bx-export-library (@ bx-ground-fns) (@ bx-hi) \"$out\" state)"
            echo '(ld "export/readback.lsp")'
            echo "(rb-readback \"$out\" :library 0 (@ bx-hi) (@ bx-ground-fns) state)" ;;
        *)
            # Including the book adds at least its own event; if the world
            # did not grow, the book was not included and nothing is written.
            echo "(if (< (@ bx-boot-hi) (@ bx-hi))
                      (bx-export-book (@ bx-ground-fns) (@ bx-boot-hi) (@ bx-boot-hi)
                                      (@ bx-hi) \"$out\" state)
                    (value :not-included))"
            echo '(ld "export/readback.lsp")'
            echo "(if (< (@ bx-boot-hi) (@ bx-hi))
                      (rb-readback \"$out\" :book (@ bx-boot-hi) (@ bx-hi) (@ bx-ground-fns) state)
                    (value :not-included))" ;;
    esac
    echo '(good-bye)'
} | timeout 1800 acl2 > "$out.log" 2>&1
status=$?
# checks/version.lsp ends ACL2 with status 3 under any version but the
# one it names.
if [ $status -eq 3 ]; then
    echo "export/book.sh stopped: $(sed -n 's/^version: //p' "$out.log")" >&2
    unlock_directory "$lock"
    exit 3
fi
if [ $status -ne 0 ]; then echo "(exit $status)" >> "$out.log"; fi
unlock_directory "$lock"
exit 0
