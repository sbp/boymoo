#!/bin/sh
# Capture native instruction snapshots, or compare them with certified books.

set -efu

build=${A64_BUILD:-build/isa/a64}
mode=${1:-capture}
mkdir -p "$build"
work=$(mktemp -d "$build/native.XXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM

TMPDIR=$(cd "$work" && pwd) \
  "${CC:-clang}" -arch arm64 -std=c11 -Wall -Wextra -Werror -O2 \
  isa/a64/native-cases.c isa/a64/native-cases.s -o "$work/cases"

case $mode in
  capture)
    "$work/cases"
    exit
    ;;
  check)
    ;;
  *)
    echo "usage: sh isa/a64/native-test.sh [capture|check]" >&2
    exit 2
    ;;
esac

acl2=${ACL2:-acl2}
books=$build/books
test -f "$books/a64/native-validation.cert"
"$work/cases" > "$work/cases.lsp"
{
  printf '(ld "package.lsp")\n(include-book "a64/native-validation")\n'
  printf '(set-guard-checking :none)\n(in-package "BOYMOO-ISA")\n'
  printf "(value-triple (let ((differences (a64-native-mismatches '"
  cat "$work/cases.lsp"
  printf '))) (if differences differences :a64-native-ok)))\n(good-bye)\n'
} > "$books/native-validation.in"
(cd "$books" && $acl2 < native-validation.in > native-validation.log)

if grep -Eq '^BOYMOO-ISA !?> :A64-NATIVE-OK$' "$books/native-validation.log"
then
  printf '%s native instruction snapshots agreed\n' "$(($(wc -l < "$work/cases.lsp") - 2))"
else
  echo "native instruction comparison failed: $books/native-validation.log" >&2
  exit 1
fi
