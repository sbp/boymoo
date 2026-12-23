#!/bin/sh

# With the compiler books at the optional source directory, certify the
# A64 assembler execution book and check its joined ACL2 Light sources.

set -efu

compiler_sources=${1:-compiler}
out=build/isa/a64
mkdir -p "$out"
work=$(mktemp -d "$out/assembler-exec.XXXXXX")
mkdir -p "$work/tmp" "$work/compiler"
TMPDIR=$PWD/$work/tmp
export TMPDIR
printf 'Assembler execution certificates are in %s.\n' "$work"

sh isa/light.sh isa/package.lsp "$compiler_sources/package.lsp" \
  isa/bits/bits.lisp isa/memory/memory.lisp isa/elf/elf.lisp isa/linux/linux.lisp \
  isa/a64/state.lisp isa/a64/decode.lisp "$compiler_sources/a64.lisp" \
  isa/a64/assembler.lisp isa/a64/darwin.lisp isa/a64/system.lisp \
  isa/a64/exec.lisp isa/a64/run.lisp isa/a64/assembler-exec.lisp

A64_BUILD=$work sh isa/a64/build.sh certify
books=$work/books
cp "$compiler_sources/package.lsp" "$compiler_sources/a64.lisp" "$work/compiler/"
cp isa/a64/assembler.lisp isa/a64/assembler-exec.lisp "$books/a64/"

cat > "$books/certify-assembler-exec.lsp" <<'ACL2'
(ld "package.lsp")
(ld "../compiler/package.lsp")
(certify-book "../compiler/a64" 2)
:u
(certify-book "a64/assembler" 2)
:u
(certify-book "a64/assembler-exec" 2)
(good-bye)
ACL2

# ACL2 is a command and may include arguments.
set -- ${ACL2:-acl2}
if (cd "$books" && "$@" < certify-assembler-exec.lsp > certify-assembler-exec.log 2>&1) \
  && test -s "$books/a64/assembler-exec.cert"
then
  printf '%s\n' 'ACL2 certified the assembler execution theorems.'
else
  printf 'Assembler execution certification failed. See %s/certify-assembler-exec.log.\n' \
    "$books" >&2
  exit 1
fi
