#!/bin/sh
# Generate and execute the assembler, bootstrap and opcode coverage cases.
# NATIVE-BUILD compiles ordered ACL2 Light files, and SOURCE-ROOT contains
# the compiler and bootstrap directories.

set -efu

if [ "$#" -ne 3 ]
then
  echo 'usage: sh isa/x64/validation/exec/coverage.sh NATIVE-BUILD SOURCE-ROOT BUILD-DIRECTORY' >&2
  exit 2
fi

native=$1
root=$2
work=$3
source=isa/x64/validation/exec
mkdir -p "$work"

TMPDIR=$work python3 "$source/source-cases.py" "$root/compiler/x64.lisp" \
  "$root/bootstrap/alpha.x64" "$root/bootstrap/gamma-to-native.beta" "$work"
sh "$native" -e BOYMOO-ISA::X64-AUDIT-COVERAGE-MAIN -o "$work/coverage" \
  "$root/compiler/package.lsp" "$root/compiler/a64.lisp" "$root/compiler/x64.lisp" \
  $(sh isa/x64/build.sh --files) "$work/source-cases.lisp" \
  "$source/audit-format.lisp" "$source/coverage.lisp"

for group in seed gamma compiler raw override
do
  (
    ulimit -t 95
    printf '%s' "$group" | "$work/coverage"
  ) > "$work/$group.out"
  cat "$work/$group.out"
  if ! awk '
    $1 ~ /^(seed|gamma|compiler|directives|opcode(-override)?-successes|sib|truncated-seed|refusals)$/ {
      seen++
      if ($2 == "0x0" || $3 != "0x0") failed = 1
    }
    END { exit (!seen || failed) }
  ' "$work/$group.out"
  then
    exit 1
  fi
done
