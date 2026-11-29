#!/bin/sh
# Certify the books of the printer's two round trips, through its
# canonical text and through its text with bare symbols, and run their
# tests with ACL2 8.7, from the root of the repository:
#
#     sh export/proofs/round-trip.sh [-d DIR] [--without-exports | --exports]
#
# With no option it certifies the books in DIR, build/export/acl2 unless
# -d names another directory, and runs every test. Two of the tests read
# files that export/run.sh writes: bare-library reads
# build/export/library.statements, and bare-book reads
# build/export/books/std/strings/pretty.statements. With no option, a
# test whose file is absent prints a line that begins with skip and does
# not run; under the commit suite (BOYMOO_SUITE set) an absent file fails
# the run instead. With --without-exports it certifies the books and runs
# every test but those two. With --exports it certifies nothing, and runs
# those two on the books already certified in DIR, failing if a file is
# absent.
#
# The commit suite (suite/jobs/proofs.py) runs --without-exports in one
# job, and --exports in another, after it and after the jobs that export
# the library and the books. Under the suite DIR is the directory acl2 of
# the job's own scratch directory, BOYMOO_SCRATCH, unless -d names
# another, and the logs of the tests are written in BOYMOO_SCRATCH;
# otherwise they are written in DIR.

usage() {
  echo 'usage: sh export/proofs/round-trip.sh [-d DIR] [--without-exports | --exports]' >&2
  exit 2
}

dir=build/export/acl2
out=
if [ -n "${BOYMOO_SUITE-}" ]
then
  out=${BOYMOO_SCRATCH:?}
  out=${out%/}
  dir=$out/acl2
fi
mode=all
while [ "$#" -gt 0 ]
do
  case $1 in
    -d)
      [ "$#" -ge 2 ] || usage
      dir=${2%/}
      shift 2
      ;;
    --without-exports)
      mode=without-exports
      shift
      ;;
    --exports)
      mode=exports
      shift
      ;;
    *)
      usage
      ;;
  esac
done
[ -n "$out" ] || out=$dir

books='base read terms rules admit check
round-trip-text round-trip-numbers round-trip-symbols round-trip-atoms
round-trip round-trip-lexical round-trip-packages round-trip-converse
round-trip-native round-trip-bare-lexical round-trip-bare-packages
round-trip-bare-form round-trip-bare-text-scan round-trip-bare-text-print
round-trip-bare-text'
tests='certificates printer-guards startup-world whole-form layout
empty-table-keys noncanonical-text acl2-package-imports
native-import-conflict world-with-books hidden-reader-package'
bare_tests='bare-certificates bare-printer-guards bare-startup-world
bare-package-lookups bare-in-package-text bare-export-spellings
bare-world-with-books'
library_file=build/export/library.statements
pretty_file=build/export/books/std/strings/pretty.statements

fail() {
  printf 'FAIL %s\n' "$1"
  echo 'round-trip checks failed'
  exit 1
}

# Runs the tests of the file $1, its copy in DIR, in one session of ACL2
# started at the root, after the forms $3 and those that follow it, and
# writes what ACL2 prints in the file $2. While ld loads the copy, the
# directory of the copy, DIR, is ACL2's connected book directory, so the
# copy includes the books of DIR.
run_tests() {
  file=$1
  log=$2
  shift 2
  {
    echo '(ld "checks/version.lsp")'
    for form
    do
      printf '%s\n' "$form"
    done
    printf '(ld "%s/%s" :ld-error-action :error)\n' "$dir" "$file"
    echo '(good-bye)'
  } | timeout -k 5 1800 acl2 > "$log" 2>&1
}

# Confirms that the log $1 says that each test after it passed.
check_tests() {
  log=$1
  shift
  for test
  do
    grep -a -x -q "ROUND-TRIP-OK $test" "$log" || fail "$test (see $log)"
    printf 'ok %s\n' "$test"
  done
}

# Whether the test $1 of the exported file $2 runs: it does if the file
# is there. Otherwise, with no option and outside the commit suite, it
# prints a line that says so and does not run; in every other case the
# run fails.
exported() {
  if [ -f "$2" ]
  then
    return 0
  fi
  if [ "$mode" = all ] && [ -z "${BOYMOO_SUITE-}" ]
  then
    printf 'skip %s (%s absent)\n' "$1" "$2"
    return 1
  fi
  fail "$1 ($2 absent)"
}

# No other script writes DIR while this one certifies in it: it holds the
# directory's lock (export/lock.sh), under which the export/certify.sh it
# runs goes on. With --exports it only reads DIR.
if [ "$mode" != exports ]
then
  mkdir -p "$dir" || fail 'book directory'
  . export/lock.sh
  lock_directory "$dir"

  sh export/certify.sh -d "$dir" || fail 'canon or core'
  echo 'ok canon'
  echo 'ok core'

  cp checker/package.lsp checks/version.lsp "$dir/" || fail 'certification inputs'

  for book in $books
  do
    case $book in
      round-trip*)
        source=export/proofs/$book.lisp
        ;;
      *)
        source=checker/$book.lisp
        ;;
    esac
    cp "$source" "$dir/$book.lisp" || fail "$book"
    rm -f "$dir/$book.cert" || fail "$book"
    (
      cd "$dir" || exit 1
      printf '(ld "version.lsp")\n(ld "package.lsp")\n(certify-book "%s" 1 nil :defaxioms-okp nil :skip-proofs-okp nil :ttags nil)\n' "$book" \
        | timeout -k 5 1800 acl2 > "$book.out" 2>&1
    ) && [ -f "$dir/$book.cert" ] || fail "$book (see $dir/$book.out)"
    seconds=$(awk '/^Time: / { seconds = $2 } END { print seconds }' "$dir/$book.out")
    printf 'ok %s (%s seconds)\n' "$book" "$seconds"
  done

  cp export/proofs/round-trip-tests.lsp export/proofs/round-trip-bare-tests.lsp "$dir/" \
    || fail 'test inputs'

  log=$out/round-trip-tests.out
  run_tests round-trip-tests.lsp "$log" || fail "ACL2 tests (see $log)"
  check_tests "$log" $tests
else
  cmp -s export/proofs/round-trip-bare-tests.lsp "$dir/round-trip-bare-tests.lsp" \
    || fail "$dir does not hold the books of the present tests (run the script without --exports first)"
fi

# The tests with bare symbols. ACL2 reads each exported file by its full
# name, made from the root, since the copy of the tests in DIR is loaded
# with DIR as the connected book directory.
library=nil
pretty=nil
checked=$bare_tests
if [ "$mode" = exports ]
then
  checked=
fi
if [ "$mode" != without-exports ]
then
  if exported bare-library "$library_file"
  then
    library="(concatenate 'string (cbd) \"$library_file\")"
    checked="$checked bare-library"
  fi
  if exported bare-book "$pretty_file"
  then
    pretty="(concatenate 'string (cbd) \"$pretty_file\")"
    checked="$checked bare-book"
  fi
fi

log=$out/round-trip-bare-tests.out
run_tests round-trip-bare-tests.lsp "$log" \
  "(f-put-global 'rt-bare-library $library state)" \
  "(f-put-global 'rt-bare-book $pretty state)" \
  || fail "ACL2 bare tests (see $log)"
check_tests "$log" $checked
awk '/^ROUND-TRIP-FORMS / { print $2 ": " $3 " forms" }' "$log"

echo 'all round-trip checks passed'
