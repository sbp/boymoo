#!/bin/sh
# Certify the printer's round-trip theorems and their checker dependencies.
# Run from the repository root.
#
#   sh export/proofs/round-trip.sh [-d DIR] [--without-exports | --exports]
#
# DIR holds the certified books. The default is build/export/acl2, or
# the acl2 subdirectory of BOYMOO_SCRATCH in a suite job. Without an
# option the script certifies the books, runs the unit tests and tests
# the available library and std/strings/pretty statement exports.
# --without-exports selects the certificates and unit tests.
# --exports tests both exports with the certificates already in DIR.

set -eu

usage() {
    printf '%s\n' 'usage: sh export/proofs/round-trip.sh [-d DIR] [--without-exports | --exports]' >&2
    exit 2
}

dir=build/export/acl2
out=
if [ -n "${BOYMOO_SUITE-}" ]; then
    out=${BOYMOO_SCRATCH:?}
    out=${out%/}
    dir=$out/acl2
fi
mode=all
while [ "$#" -gt 0 ]; do
    case $1 in
        -d) [ "$#" -ge 2 ] || usage
            dir=${2%/}
            shift 2 ;;
        --without-exports) mode=without-exports; shift ;;
        --exports) mode=exports; shift ;;
        *) usage ;;
    esac
done
[ -n "$out" ] || out=$dir

fail() {
    printf 'round-trip.sh: %s\n' "$1" >&2
    exit 1
}

books='round-trip-text round-trip-numbers round-trip-symbols round-trip-bare-lexical
round-trip-atoms round-trip round-trip-bare-form round-trip-native round-trip-bare-text
round-trip-converse round-trip-lexical'

certify() {
    book=$1
    count=$2
    shift 2
    rm -f "$dir/$book.cert"
    if ! (
        cd "$dir"
        {
            printf '%s\n' '(ld "version.lsp")' "(set-ld-error-action '(:exit 1) state)"
            printf '%s\n' "(set-inhibit-output-lst '(proof-tree prove observation history warning))"
            printf '%s\n' '(ld "checker-package.lsp" :ld-error-action :error)'
            for event; do printf '%s\n' "$event"; done
            printf '(certify-book "%s" %s nil :defaxioms-okp nil :skip-proofs-okp nil :ttags nil)\n' "$book" "$count"
            printf '%s\n' '(good-bye)'
        } | timeout -k 5 1800 acl2 > "$book.out" 2>&1
    ) || [ ! -s "$dir/$book.cert" ]; then
        fail "ACL2 did not certify $book (see $dir/$book.out)"
    fi
    seconds=$(awk '/^Time: / { seconds = $2 } END { print seconds }' "$dir/$book.out")
    printf 'ok %s (%s seconds)\n' "$book" "$seconds"
}

run_tests() {
    script=$1
    log=$out/${script%.lsp}.out
    shift
    if ! {
        printf '%s\n' '(ld "checks/version.lsp")' "(set-ld-error-action '(:exit 1) state)"
        printf '%s\n' "(set-inhibit-output-lst '(proof-tree prove observation history warning))"
        printf '%s\n' "(f-put-global 'rt-root (cbd) state)"
        for event; do printf '%s\n' "$event"; done
        printf '(ld "%s/%s" :ld-error-action :error)\n' "$dir" "$script"
        printf '%s\n' '(good-bye)'
    } | timeout -k 5 1800 acl2 > "$log" 2>&1; then
        fail "ACL2 tests failed (see $log)"
    fi
}

check_test() {
    if ! grep -a -qx "ROUND-TRIP-OK $1" "$log"; then
        fail "$1 failed (see $log)"
    fi
    printf 'ok %s\n' "$1"
}

mkdir -p "$out"
if [ "$mode" != exports ]; then
    . export/lock.sh
    lock_directory "$dir"

    sh export/certify.sh -d "$dir"
    cp checks/version.lsp "$dir/version.lsp"
    cp checker/src/package.core "$dir/checker-package.lsp"
    cp checker/src/text.core "$dir/checker-text.lisp"
    cp checker/src/reader.core "$dir/checker-reader.lisp"
    certify checker-text 1
    certify checker-reader 2 '(include-book "checker-text" :uncertified-okp nil)'

    for book in $books; do
        cp "export/proofs/$book.lisp" "$dir/$book.lisp"
        case $book in
            round-trip-native)
                certify "$book" 2 '(include-book "centaur/bitops/portcullis" :dir :system :uncertified-okp nil)' ;;
            round-trip-converse)
                certify "$book" 2 '(include-book "std/portcullis" :dir :system :uncertified-okp nil)' ;;
            *) certify "$book" 1 ;;
        esac
    done

    cp export/proofs/round-trip-tests.lsp export/proofs/round-trip-bare-tests.lsp "$dir/"
    run_tests round-trip-tests.lsp
    for test in certificates printer-guards startup-world canonical-atom-span symbol-cases accepted-layout \
                available-native-names refused-texts whole-text package-visibility world-with-books; do
        check_test "$test"
    done
    unlock_directory "$dir"
fi

if [ "$mode" != without-exports ]; then
    cmp -s export/proofs/round-trip-bare-tests.lsp "$dir/round-trip-bare-tests.lsp" ||
        fail "certify the books in $dir before running the export tests"
    library=nil
    pretty=nil
    expected=
    for book in library book; do
        case $book in
            library) file=build/export/library.statements ;;
            book) file=build/export/books/std/strings/pretty.statements ;;
        esac
        if [ -f "$file" ]; then
            path="(concatenate 'string (cbd) \"$file\")"
            case $book in library) library=$path ;; book) pretty=$path ;; esac
            expected="$expected bare-$book"
        elif [ "$mode" = exports ] || [ -n "${BOYMOO_SUITE-}" ]; then
            fail "$file is absent"
        else
            printf 'skip bare-%s (%s absent)\n' "$book" "$file"
        fi
    done
    if [ -n "$expected" ]; then
        run_tests round-trip-bare-tests.lsp \
            "(f-put-global 'rt-bare-library $library state)" \
            "(f-put-global 'rt-bare-book $pretty state)"
        for test in $expected; do check_test "$test"; done
        awk '/^ROUND-TRIP-FORMS / { print $2 ": " $3 " forms" }' "$log"
    fi
fi

echo 'all round-trip checks passed'
