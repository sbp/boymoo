#!/bin/sh
# Makes, with ACL2 and its exporter, the program text that light-to-core must
# give for each small test program of bootstrap/test/light-cases/. From the
# root of the repository:
#
#   sh bootstrap/test/light-expect.sh ROOT NAME...
#
# ROOT is the directory that holds export/, checks/, spec/, canonicaliser/,
# forms/ and the builds of build/export/ (. from the root of the
# repository). Each NAME is a case: bootstrap/test/light-cases/NAME.lisp, a
# book that includes no other book, and, if the book is not in the package
# ACL2, NAME.lsp, the defpkg forms of its packages, which stand before it in
# its text and in the portcullis of its certificate. ACL2 certifies a copy
# of it in WORK/cases/, and the exporter exports it there with
# the commands of export/book.sh (bx-export-book of export/export.lsp); the
# expected text, bootstrap/test/light-cases/NAME.expected, is then built as
# light-oracle.sh builds the checker's: the package statements of
# spec/ground.txt and of the book's statements, the define forms of
# spec/ground.txt, the define forms of ACL2's library that the book reaches
# (forms.sh reach, as checker/library.sh picks them, leaving out HARD-ERROR
# and THROW-NONEXEC-ERROR as compiler/build.sh does), and the book's program
# text, as canonical text. It needs acl2, ACL2 8.7, on the PATH. The tools of
# ROOT run under BOYMOO_SUITE, so that they build nothing outside this
# directory.
#
# WORK is the directory of the working files of these tests, which
# bootstrap/test/light-work.sh gives: build/light-to-core/ when the script
# is run by hand.

set -eu

. bootstrap/test/light-work.sh

if [ $# -lt 2 ]
then
  echo "usage: sh bootstrap/test/light-expect.sh ROOT NAME..." >&2
  exit 2
fi
root=$1
shift
here=$(pwd)
cases=bootstrap/test/light-cases
dir=$work/cases
scratch=$work/scratch
mkdir -p "$dir" "$scratch"

# Runs the tool $1 of ROOT with the arguments after it, from ROOT.
tool() {
  script=$1
  shift
  (
    cd "$root"
    BOYMOO_SUITE=1 BOYMOO_SCRATCH=$scratch sh "$script" "$@"
  )
}

# HARD-ERROR and THROW-NONEXEC-ERROR are left out of the library's define
# forms, as compiler/build.sh leaves them out, so that a call of either
# stops a run, as in ACL2.
printf '%s\n' \
  '(define COMMON-LISP::NIL (ACL2::HARD-ERROR (ACL2::CTX ACL2::STR ACL2::ALIST) (COMMON-LISP::QUOTE COMMON-LISP::NIL)))' \
  '(define COMMON-LISP::NIL (ACL2::THROW-NONEXEC-ERROR (ACL2::FN ACL2::ACTUALS) (COMMON-LISP::QUOTE COMMON-LISP::NIL)))' \
  > "$dir/no-definition.core"

for name in "$@"
do
  cp "$cases/$name.lisp" "$dir/$name.lisp"
  rm -f "$dir/$name.cert" "$dir/$name.statements" "$dir/$name.program"
  {
    printf '%s\n' '(ld "checks/version.lsp")'
    if [ -f "$cases/$name.lsp" ]
    then
      printf '(ld "%s/%s")\n' "$here/$cases" "$name.lsp"
      printf '(certify-book "%s/%s" 1)\n' "$dir" "$name"
    else
      printf '(certify-book "%s/%s" 0)\n' "$dir" "$name"
    fi
    printf '%s\n' '(good-bye)'
  } > "$dir/$name.certify.lsp"
  (
    cd "$root"
    acl2 < "$dir/$name.certify.lsp" > "$dir/$name.certify.log" 2>&1
  ) || true
  if [ ! -f "$dir/$name.cert" ]
  then
    echo "light-expect.sh: ACL2 did not certify $name; see $dir/$name.certify.log" >&2
    exit 1
  fi

  {
    printf '%s\n' '(in-package "ACL2")'
    printf '%s\n' '(ld "checks/version.lsp")'
    printf '%s\n' "(set-inhibit-output-lst '(warning warning! observation prove proof-tree event summary history))"
    printf '%s\n' '(assign bx-boot-hi (max-absolute-event-number (w state)))'
    printf '(include-book "%s/%s" :uncertified-okp nil)\n' "$dir" "$name"
    printf '%s\n' '(assign bx-hi (max-absolute-event-number (w state)))'
    printf '%s\n' '(ld "build/export/ground-fns.lsp")'
    printf '%s\n' '(include-book "build/export/acl2/canon" :uncertified-okp nil)'
    printf '%s\n' '(include-book "build/export/acl2/guards" :uncertified-okp nil)'
    printf '%s\n' '(ld "export/export.lsp")'
    printf '%s\n' '(set-guard-checking t)'
    printf '(bx-export-book (@ bx-ground-fns) (@ bx-boot-hi) (@ bx-boot-hi) (@ bx-hi) "%s/%s" state)\n' "$dir" "$name"
    printf '%s\n' '(good-bye)'
  } > "$dir/$name.export.lsp"
  (
    cd "$root"
    acl2 < "$dir/$name.export.lsp" > "$dir/$name.export.log" 2>&1
  ) || true
  if [ ! -s "$dir/$name.program" ]
  then
    echo "light-expect.sh: the exporter wrote no program text for $name; see $dir/$name.export.log" >&2
    exit 1
  fi

  {
    tool canonicaliser/canonicalise.sh -w package -w hidden-package spec/ground.txt "$dir/$name.statements"
    tool canonicaliser/canonicalise.sh -w define spec/ground.txt
    tool forms/forms.sh reach build/export/library.statements -k spec/ground.txt \
      -k "$dir/no-definition.core" -k "$dir/$name.statements" -c "$dir/$name.statements"
    tool canonicaliser/canonicalise.sh -p build/export/library.statements -p "$dir/$name.statements" \
      "$dir/$name.program"
  } > "$dir/$name.expected"
  cp "$dir/$name.expected" "$cases/$name.expected"
  echo "$name: $(tool forms/forms.sh count "$here/$cases/$name.expected") forms"
done
