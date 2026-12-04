#!/bin/sh
# Builds the checker, from the root of the repository:
#
#     sh checker/build.sh
#
# It copies the books of checker/ into build/checker/acl2/, has ACL2
# certify each that changed and every book after it, in logic mode, so that
# ACL2 proves the termination of every function; exports the checker with
# export/book.sh, which writes its statements and its program text; and
# writes build/checker/library.statements, the startup definitions that
# the checker needs beyond spec/ground.txt. The forms tool selects their
# dependency closure from ACL2's initial-world library (checker/library.sh).
# For the library it exports ACL2's library with export/book.sh if its
# statements are missing or older than the exporter or the ground theory.
# EXPORT_LIBRARY selects the export's prefix, which defaults to
# build/export/library.  It needs ACL2 8.7 on the PATH;
# export/book.sh stops under any other version.  It prints nothing unless
# something fails, and then it exits with status 1.
#
# Under the commit suite (suite/README.md), which sets BOYMOO_SUITE, the
# suite's job checker.build alone builds the checker, and sets
# BOYMOO_CHECKER_BUILD=1 to do so.  Called from any other job, the script
# builds nothing: it confirms that what it writes is there, and otherwise
# exits with status 1.

if [ -n "${BOYMOO_SUITE-}" ] && [ "${BOYMOO_CHECKER_BUILD-}" != 1 ]
then
  for f in acl2/check.cert checker.statements checker.program library.statements
  do
    if [ ! -s "build/checker/$f" ]
    then
      echo "checker/build.sh: build/checker/$f is missing; the suite's job checker.build writes it" >&2
      exit 1
    fi
  done
  exit 0
fi

books="base read terms rules admit check"
dir=build/checker/acl2

# No other script writes build/checker/ while this one does: it holds the
# directory's lock (export/lock.sh) to its end.
. export/lock.sh
lock_directory build/checker
mkdir -p "$dir"

# A book is certified again when it or a book before it changed.
stale=0
if ! cmp -s checker/package.lsp "$dir/package.lsp"; then
    cp checker/package.lsp "$dir/package.lsp"
    stale=1
fi
for b in $books; do
    if ! cmp -s "checker/$b.lisp" "$dir/$b.lisp"; then
        cp "checker/$b.lisp" "$dir/$b.lisp"
        stale=1
    fi
    if [ $stale -eq 1 ] || [ ! -f "$dir/$b.cert" ]; then
        stale=1
        rm -f "$dir/$b.cert"
        (cd "$dir" &&
         printf '(ld "package.lsp")\n(certify-book "%s" 1)\n' "$b" |
             acl2 > "$b.out" 2>&1)
        if [ ! -f "$dir/$b.cert" ]; then
            echo "checker/build.sh: ACL2 did not certify checker/$b.lisp; see $dir/$b.out" >&2
            exit 1
        fi
    fi
done

# The exported statements and program text of the checker.
out=build/export/books/$dir/check
if [ $stale -eq 1 ] || [ ! -s "$out.program" ] || [ ! -s "$out.statements" ] ||
   [ "$dir/check.cert" -nt "$out.program" ] ||
   [ export/export.lsp -nt "$out.program" ] ||
   [ export/core.lisp -nt "$out.program" ] ||
   [ spec/ground.txt -nt "$out.program" ]; then
    sh export/book.sh "$dir/check" || exit 1
    # Each form of the readback ends with two counts, which must agree
    # (readback_agrees, of compiler/readback.sh).
    . compiler/readback.sh
    if [ ! -s "$out.program" ] || ! readback_agrees "$out.readback"
    then
      echo "checker/build.sh: the export of the checker failed; see $out.log" >&2
      exit 1
    fi
fi
cp "$out.statements" build/checker/checker.statements
cp "$out.program" build/checker/checker.program

library=${EXPORT_LIBRARY:-build/export/library}.statements
if [ ! -s "$library" ] ||
   [ export/export.lsp -nt "$library" ] ||
   [ export/core.lisp -nt "$library" ] ||
   [ spec/ground.txt -nt "$library" ]; then
    sh export/book.sh :library > /dev/null || exit 1
fi
lib=build/checker/library.statements
if [ ! -f "$lib" ] || [ "$out.statements" -nt "$lib" ] ||
   [ "$library" -nt "$lib" ] || [ spec/ground.txt -nt "$lib" ] ||
   [ forms/forms.core -nt "$lib" ] || [ canonicaliser/canonicaliser.core -nt "$lib" ]
then
  sh checker/library.sh spec/ground.txt "$out.statements" "$library" "$lib.tmp" || exit 1
  mv "$lib.tmp" "$lib" || exit 1
fi
unlock_directory build/checker
exit 0
