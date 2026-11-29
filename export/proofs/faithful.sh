#!/bin/sh
# Certify the faithfulness books and run the world and counterexample
# tests, from the root of the repository:
#
#     sh export/proofs/faithful.sh [-d DIR] [--books | --part PART]
#
# With no option it certifies the books in DIR, build/export/acl2 unless
# -d names another directory, and runs every test in one session of ACL2.
# With --books it certifies the books and runs no test. With --part it
# certifies nothing, and runs only the tests of PART, one of the parts
# named below, in a session of its own, on the books already certified in
# DIR. Every session admits the same events in the same order, whatever
# tests it runs, so each test sees the same world in every session
# (export/proofs/faithful-tests.lsp). The commit suite
# (suite/jobs/proofs.py) certifies the books in one job and runs each part
# in a job of its own; under it (BOYMOO_SUITE set) the logs of the tests
# and the ground functions are written in the job's own scratch
# directory, BOYMOO_SCRATCH, and DIR is the directory acl2 there unless -d
# names another.

# The parts of the tests, of about equal time in the single session: part
# 1 has the world tests of the initial world and of the worlds with defpun
# and with alist-equiv, and part 2 the four other world tests and every
# other test.
parts='1 2'

usage() {
  echo 'usage: sh export/proofs/faithful.sh [-d DIR] [--books | --part PART]' >&2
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
part=
while [ "$#" -gt 0 ]
do
  case $1 in
    -d)
      [ "$#" -ge 2 ] || usage
      dir=${2%/}
      shift 2
      ;;
    --books)
      mode=books
      shift
      ;;
    --part)
      [ "$#" -ge 2 ] || usage
      mode=part
      part=$2
      case " $parts " in
        *" $part "*)
          ;;
        *)
          usage
          ;;
      esac
      shift 2
      ;;
    *)
      usage
      ;;
  esac
done
[ -n "$out" ] || out=$dir

# No other script writes DIR while this one does: it holds the
# directory's lock (export/lock.sh), under which the export/certify.sh
# it runs goes on. With --part it only reads DIR, so that two parts can
# run at once.
if [ "$mode" != part ]
then
  . export/lock.sh
  lock_directory "$dir"
fi

books='faithful-origin faithful-routing faithful-kinds faithful-definitions
faithful-world faithful-packages faithful-choice faithful-conjuncts
faithful-constraints faithful-candidates faithful-constraint-names
faithful-constraint-outcomes faithful-reserve faithful-label-spelling faithful-generated-names
faithful-program-data faithful-program-items faithful-program faithful-attachments'

# Read the annotation record from the certificate file. The three
# entries must be present, with no skips, axioms, or trust tags.
certificate_check() {
  printf '%s\n' \
    "(mv-let (erp pair state)" \
    "  (cert-annotations-and-checksum-from-cert-file \"$dir/$1.lisp\" state)" \
    "  (if (and (not erp) (equal (car pair) '((:skipped-proofsp) (:axiomsp) (:ttags))))" \
    "      (prog2$ (cw \"~%faithful certificate ok~%\") (value :ok))" \
    "    (prog2$ (cw \"~%faithful certificate failed~%\") (value :failed))))"
}

# Certifies each book afresh, after the printer and the core.
certify_books() {
  if ! sh export/certify.sh -d "$dir"
  then
    echo 'exporter prerequisites failed'
    echo 'some faithfulness checks failed'
    exit 1
  fi
  for book in $books
  do
    if ! cp "export/proofs/$book.lisp" "$dir/$book.lisp" ||
      ! rm -f "$dir/$book.cert"
    then
      echo "$book failed to prepare"
      failed=1
      continue
    fi
    {
      echo '(ld "checks/version.lsp")'
      portcullis=0
      if [ "$book" = faithful-label-spelling ]
      then
        # ACL2 reads the packages in the string lemmas and their certificates.
        for packages in std/portcullis data-structures/portcullis
        do
          printf '(include-book "%s" :dir :system :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)\n' "$packages"
        done
        portcullis=2
      fi
      printf '(certify-book "%s/%s" %s :default :skip-proofs-okp nil :defaxioms-okp nil :ttags nil :pcert nil)\n' "$dir" "$book" "$portcullis"
      certificate_check "$book"
      echo '(good-bye)'
    } | timeout -k 5 1800 acl2 > "$dir/$book.out" 2>&1
    if [ "$?" -eq 0 ] && [ -f "$dir/$book.cert" ] &&
      grep -Fxq 'faithful certificate ok' "$dir/$book.out"
    then
      seconds=$(awk '/^Time:/ {seconds=$2} END {print seconds}' "$dir/$book.out")
      echo "$book ok ($seconds s)"
    else
      echo "$book failed (see $dir/$book.out)"
      failed=1
    fi
  done
}

failed=0
if [ "$mode" != part ]
then
  certify_books
fi

if [ "$mode" = books ]
then
  if [ "$failed" -eq 0 ]
  then
    echo 'all faithfulness books certified'
  else
    echo 'some faithfulness books failed'
  fi
  exit "$failed"
fi

# Each test after the part it belongs to.
tests() {
  cat <<'TESTS'
1 initial world
2 world with hidden packages
1 world with defpun
1 world with alist-equiv
2 world with abstract stobjs
2 world with dft-ex
2 world with statement and program examples
2 library statement data
2 library constraint outcomes
2 library program data
2 book statement data
2 book constraint outcomes
2 book program data
2 constraint with guard holders
2 strengthened nullary choice
2 constraint label exhaustion
2 library constraint label exhaustion
2 constraint labels and deferred definitions
2 definition equation of a constraint sibling
2 unlisted constrained functions
2 library axiom outside the ground theory
2 imported constraint label passed over
2 different ruler-extenders
2 nested constraint shares a generated label
TESTS
}

# The names of the tests to run, one to a line.
if [ "$mode" = part ]
then
  selected=$(tests | sed -n "s/^$part //p")
  log=$out/faithful-tests-$part.out
else
  selected=$(tests | sed 's/^[^ ]* //')
  log=$out/faithful-tests.out
fi

tested=1
if [ "$failed" -eq 0 ]
then
  # The functions that the define forms of the ground theory define, as
  # ACL2's own reader reads spec/ground.txt (export/ground-fns.sh).
  . export/ground-fns.sh
  if [ -n "${BOYMOO_SUITE-}" ]
  then
    ground_fns "$out/ground-fns.lsp" "$dir/canon"
  else
    ground_fns
  fi
  if [ "$?" -ne 0 ]
  then
    echo "ACL2 could not read spec/ground.txt; see $ground_fns_file.log"
    echo 'some faithfulness checks failed'
    exit 1
  fi

  # The session loads the tests with the directory of the books in place
  # of build/export/acl2, and selects the tests to evaluate.
  {
    echo '(ld "checks/version.lsp")'
    printf '(ld "%s")\n' "$ground_fns_file"
    echo '(assign faithful-ground-fns (@ bx-ground-fns))'
    if [ "$mode" = part ]
    then
      printf '%s\n' "$selected" \
        | sed 's/.*/ "&"/' \
        | sed '1s/^/(assign faithful-selection (quote (/' \
        | sed '$s/$/)))/'
    else
      echo '(assign faithful-selection t)'
    fi
    sed "s|\"build/export/acl2/|\"$dir/|" export/proofs/faithful-tests.lsp
    cat export/proofs/faithful-outcome-tests.lsp export/proofs/faithful-counterexamples.lsp
    echo '(good-bye)'
  } | timeout -k 5 1800 acl2 > "$log" 2>&1
  tested=$?
  if grep -q '^ACL2 Error' "$log"
  then
    tested=1
  fi
fi

while IFS= read -r test
do
  if [ "$tested" -eq 0 ] && grep -Fxq "faithful-test: $test ok" "$log"
  then
    echo "$test ok"
  else
    echo "$test failed (see $log)"
    failed=1
  fi
done <<TESTS
$selected
TESTS

if [ "$failed" -eq 0 ]
then
  echo 'all faithfulness checks passed'
else
  echo 'some faithfulness checks failed'
fi
exit "$failed"
